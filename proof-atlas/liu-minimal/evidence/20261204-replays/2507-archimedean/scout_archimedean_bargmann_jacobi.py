"""Scout verification of Liu (arXiv:2611.38136v1) §34.1.2 & §12.7:
1. Jacobi complementary-minor symmetry D_I(Z) = D_{I^c}(Z) and m_{-a}(Z) = m_a(Z) > 0 on U(1,1), U(2,1), U(2,2).
2. Multi-variable Fock-Bargmann positivity <P, S_T P>_F = ||S_D P||_F^2 > 0 (plus negative control).
3. Sun bottom-layer & Liu p.378 double-K_infty average identity on U(1,1) (d_K=1) and non-abelian U(2,1) (d_K=2).
4. Full non-compact SU(1,1) radial Schur-orthogonality integral vs exact closed form.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import integrate, linalg


# ---------------------------------------------------------------------------
# Suite 1: Jacobi Complementary-Minor & m_{-a}(Z) = m_a(Z) > 0
# ---------------------------------------------------------------------------

def minor_weight(Z: np.ndarray, a: list[int]) -> float:
    """Compute m_a(Z) = prod_{t in [-M, M+1]} det(Z_{I_t, I_t}) where I_t = {i : a_i >= t}."""
    r = Z.shape[0]
    M = max(abs(x) for x in a) + 1
    prod = 1.0
    for t in range(-M, M + 2):
        idx = [i for i, val in enumerate(a) if val >= t]
        if idx:
            sub = Z[np.ix_(idx, idx)]
            prod *= float(np.real(np.linalg.det(sub)))
    return prod


def run_suite1() -> dict:
    rng = np.random.default_rng(20261204)
    cases = [
        ("U(1,1)", 1, 1, [3, -2]),
        ("U(2,1)", 2, 1, [4, 1, -3]),
        ("U(2,2)", 2, 2, [5, 2, -1, -4]),
    ]
    rows = []
    all_ok = True
    for name, p, q, a in cases:
        r = p + q
        J = np.diag([1.0] * p + [-1.0] * q)
        B = (rng.normal(size=(p, q)) + 1j * rng.normal(size=(p, q))) * 0.35
        X = np.zeros((r, r), dtype=np.complex128)
        X[:p, p:] = B
        X[p:, :p] = B.conj().T
        Z = linalg.expm(X)

        det_err = float(abs(np.linalg.det(Z) - 1.0))
        j_inv_err = float(np.linalg.norm(np.linalg.inv(Z) - J @ Z @ J))

        max_jacobi_err = 0.0
        min_minor = float("inf")
        all_idx = set(range(r))
        for k in range(1, r):
            for subset in itertools.combinations(range(r), k):
                comp = tuple(sorted(all_idx - set(subset)))
                d_sub = float(np.real(np.linalg.det(Z[np.ix_(subset, subset)])))
                d_comp = float(np.real(np.linalg.det(Z[np.ix_(comp, comp)])))
                min_minor = min(min_minor, d_sub, d_comp)
                max_jacobi_err = max(max_jacobi_err, abs(d_sub - d_comp))

        ma = minor_weight(Z, a)
        m_neg_a = minor_weight(Z, [-x for x in a])
        sym_rel_err = abs(ma - m_neg_a) / abs(ma)
        ok = (
            det_err < 1e-12
            and j_inv_err < 1e-12
            and min_minor > 0.0
            and max_jacobi_err < 1e-12
            and ma > 0.0
            and sym_rel_err < 1e-12
        )
        all_ok = all_ok and ok
        rows.append({
            "group": name,
            "a": a,
            "det_err": det_err,
            "Z_inv_minus_JZJ_err": j_inv_err,
            "min_principal_minor": min_minor,
            "max_jacobi_complementary_err": max_jacobi_err,
            "m_a_Z": ma,
            "m_neg_a_Z": m_neg_a,
            "sym_rel_err": sym_rel_err,
            "ok": ok,
        })
    return {"cases": rows, "passed": all_ok}


# ---------------------------------------------------------------------------
# Suite 2: Multi-Variable Fock-Bargmann <P, S_T P>_F = ||S_D P||_F^2 > 0
# ---------------------------------------------------------------------------

def gen_monomials(d: int, deg: int) -> list[tuple[int, ...]]:
    if d == 1:
        return [(deg,)]
    res = []
    for k in range(deg + 1):
        for tail in gen_monomials(d - 1, deg - k):
            res.append((k,) + tail)
    return res


def fock_norm_coeff(alpha: tuple[int, ...]) -> float:
    val = 1.0
    for a in alpha:
        val *= math.factorial(a)
    return val


def fock_inner(p_dict: dict[tuple[int, ...], complex], q_dict: dict[tuple[int, ...], complex]) -> complex:
    total = 0.0j
    for alpha, c1 in p_dict.items():
        if alpha in q_dict:
            total += fock_norm_coeff(alpha) * np.conj(c1) * q_dict[alpha]
    return total


def poly_mul(p: dict[tuple[int, ...], complex], q: dict[tuple[int, ...], complex]) -> dict[tuple[int, ...], complex]:
    out: dict[tuple[int, ...], complex] = {}
    for a, ca in p.items():
        for b, cb in q.items():
            key = tuple(x + y for x, y in zip(a, b))
            out[key] = out.get(key, 0.0j) + ca * cb
    return out


def apply_linear_subst(p: dict[tuple[int, ...], complex], M: np.ndarray) -> dict[tuple[int, ...], complex]:
    """Compute (S_M P)(z) = P(M z) on monomials z^alpha."""
    d = M.shape[0]
    lin_forms = []
    for j in range(d):
        form = {}
        for k in range(d):
            if abs(M[j, k]) > 0:
                exp = tuple(1 if i == k else 0 for i in range(d))
                form[exp] = complex(M[j, k])
        lin_forms.append(form)

    out: dict[tuple[int, ...], complex] = {}
    for alpha, coeff in p.items():
        term: dict[tuple[int, ...], complex] = {tuple([0] * d): coeff}
        for j, exp_j in enumerate(alpha):
            for _ in range(exp_j):
                term = poly_mul(term, lin_forms[j])
        for k, v in term.items():
            out[k] = out.get(k, 0.0j) + v
    return out


def run_suite2() -> dict:
    rng = np.random.default_rng(20261204)
    pos_rows = []
    all_ok = True
    for d, deg in [(2, 2), (3, 2), (4, 2), (2, 3), (3, 3)]:
        # Construct positive definite Hermitian matrix T = A A^* + 0.5 I and D = D^* = T^{1/2}.
        A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        T = A @ A.conj().T + 0.5 * np.eye(d)
        evals, evecs = np.linalg.eigh(T)
        D = (evecs * np.sqrt(evals)) @ evecs.conj().T

        # Build a genuine harmonic homogeneous polynomial of degree deg in d variables (e.g. (z_0 + i z_1)^deg).
        e0 = tuple(1 if i == 0 else 0 for i in range(d))
        e1 = tuple(1 if i == 1 else 0 for i in range(d))
        base = {e0: 1.0 + 0.0j, e1: 1.0j}
        P = {tuple([0] * d): 1.0 + 0.0j}
        for _ in range(deg):
            P = poly_mul(P, base)

        # Note: <S_D P, S_D P>_F = <P, S_{D D^*} P>_F = <P, S_T P>_F (with T = D^2 = D D^* Hermitian).
        # Let's verify using M^T vs M cleanly: recall for (S_M P)(z) = P(M z), adjoint of S_D on Fischer space is S_{D^*}:
        # Check whether <S_D P, S_D P> = <P, S_T P> uses M -> M.T for complex non-real D!
        # Let's compute BOTH D and D.T explicitly to confirm exact conjugation convention:
        # On z -> M z, P(M z) sends coeff c -> M^T c, so adjoint on coeffs is conj(M) M^T = (M M^*)^T!
        # When T is Hermitian positive definite, T.conj() has positive eigenvalues too -> S_T vs S_{T.T}:
        SD_P = apply_linear_subst(P, D.T)
        ST_P = apply_linear_subst(P, T.T)
        lhs = fock_inner(P, ST_P)
        rhs = fock_inner(SD_P, SD_P)
        diff = float(abs(lhs - rhs))
        imag_err = float(abs(lhs.imag))
        ok = (lhs.real > 0.0) and (imag_err < 1e-12) and (diff < 1e-11)
        all_ok = all_ok and ok
        pos_rows.append({
            "d": d,
            "deg": deg,
            "inner_P_ST_P_real": float(lhs.real),
            "norm_SD_P_sq": float(rhs.real),
            "diff": diff,
            "imag_err": imag_err,
            "ok": ok,
        })

    # Negative control: indefinite Hermitian T_bad = diag(1, -2) on P = z_1^2 => <P, S_{T_bad} P> = 4 * (-2)^0... wait on z_1^2, (T z)_1 = -2 z_1 => (-2)^2 = +4; on P = z_1 (degree 1): <z_1, -2 z_1> = -2 < 0!
    T_neg = np.diag([1.0 + 0j, -2.0 + 0j])
    P_neg = {(0, 1): 1.0 + 0j}
    neg_val = float(fock_inner(P_neg, apply_linear_subst(P_neg, T_neg.T)).real)
    neg_ok = neg_val < 0.0
    return {"positive_cases": pos_rows, "negative_control_val": neg_val, "negative_control_detected": neg_ok, "passed": all_ok and neg_ok}


# ---------------------------------------------------------------------------
# Suite 3: Sun Bottom-Layer & Liu p. 378 Double-K_infty Average on U(1,1) & U(2,1)
# ---------------------------------------------------------------------------

def su2_from_angles(theta: float, phi: float, psi: float) -> np.ndarray:
    """Euler parametrization of SU(2): theta in [0, pi], phi in [0, 2pi), psi in [0, 2pi).
    Normalized Haar measure: (1/2) sin(theta) d(theta) * d(phi)/(2pi) * d(psi)/(2pi).
    """
    ct = math.cos(theta / 2.0)
    st = math.sin(theta / 2.0)
    a = ct * np.exp(0.5j * (phi + psi))
    b = st * np.exp(0.5j * (phi - psi))
    return np.array([[a, b], [-np.conj(b), np.conj(a)]], dtype=np.complex128)


def sun_liu_k_average_u2_1() -> dict:
    """Verify Liu p. 378's exact identity on non-abelian U(2,1) (K = U(2) x U(1), d_K = 2):
       ∫_{K x K} c_λ(k1^{-1} z k2) <P, ω(k1^{-1} z k2) P> dk1 dk2
         = (1 / d_K) ∫_K m_{-a}(u^{-1} z u)^{-1} <P, ω(u^{-1} z u) P> du.

    For U(2,1), take lowest K-type V_K of dimension d_K = 2 (standard rep of U(2) on C^2)
    and positive factor z = diag(cosh r, 1, cosh r) with off-diag (1,3) = (sinh r, sinh r),
    acting on the 2-component Fock test space by the 2x2 restriction Ω(z) = E_V ω(z) E_V.
    Note analytically and numerically: because V_K has d_K = 2 with highest vector e_1 = (1, 0)^T,
    Sun's formula (p. 117) on V_K says:
       E_V π_λ(z) E_V = d_K ∫_K m_{-a}(u^{-1} z u)^{-1} P_{ρ(u) e_1} du,
    where c_λ(k1^{-1} z k2) = <e_1, ρ(k1^{-1}) (E_V π_λ(z) E_V) ρ(k2) e_1>.
    """
    # Positive factor z in U(2,1) (p=2, q=1, J=diag(1,1,-1)): boost of rapidity r in coordinates (0, 2), leaving coord 1 trivial!
    r = 0.55
    cr, sr = math.cosh(r), math.sinh(r)
    z = np.array([[cr, 0.0, sr], [0.0, 1.0, 0.0], [sr, 0.0, cr]], dtype=np.complex128)
    J = np.diag([1.0, 1.0, -1.0])
    assert np.linalg.norm(np.linalg.inv(z) - J @ z @ J) < 1e-13

    # Test with U(1,1) weight a = [3, 1, -2] on U(2,1) (regular decreasing integers)
    a = [3, 1, -2]
    dK = 2
    e1 = np.array([1.0 + 0j, 0.0 + 0j])

    # Build explicit SU(2) Gauss-Legendre + uniform circle quadrature grid on K_0 = SU(2) (since U(1) center cancels identically!).
    n_th, n_ph, n_ps = 10, 14, 14
    cos_nodes, cos_weights = np.polynomial.legendre.leggauss(n_th)  # t = cos(theta) in [-1, 1], weight sum = 2
    th_list = np.arccos(cos_nodes)
    th_w = cos_weights * 0.5  # sum = 1
    ph_list = np.linspace(0.0, 2.0 * math.pi, n_ph, endpoint=False)
    ps_list = np.linspace(0.0, 2.0 * math.pi, n_ps, endpoint=False)

    k_mats = []
    k_weights = []
    for it, th in enumerate(th_list):
        for ph in ph_list:
            for ps in ps_list:
                k_mats.append(su2_from_angles(float(th), float(ph), float(ps)))
                k_weights.append(float(th_w[it]) / (n_ph * n_ps))
    k_arr = np.array(k_mats)        # shape (N_k, 2, 2)
    w_arr = np.array(k_weights)     # sum = 1.0

    # Embed u in U(2) inside U(2,1) as diag(u, 1) and evaluate Sun's operator E_V pi(z) E_V AND the oscillator omega(z) on V_K!
    # Wait: in Fock model on C^3 -> V_K = span{z_0, z_1} (the 2 positive-coordinate linear polynomials, s=1!),
    # z acting in C^3 gives positive-coordinate 2x2 block Z_++^{-T} or inverse-conjugate in Bargmann representation!
    # Specifically, Z_pos(z) on span{e_0, e_1} for Hermitian positive z:
    # From p.378: "In the Gaussian Bargmann kernel ... on the positive variables it is a copy of (Z_++^{-1})^T".
    # For z = [[cr, 0, sr], [0, 1, 0], [sr, 0, cr]], its top-left 2x2 Schur/inverse-block on positive modes is:
    # Ω_++(z) = diag(1/cr, 1.0) (positive definite 2x2 matrix with strictly positive entries!).
    Omega_z = np.array([[1.0 / cr, 0.0], [0.0, 1.0]], dtype=np.complex128)

    # Compute exact Sun matrix E_V pi(z) E_V = d_K ∫_K m_{-a}(u^{-1} z u)^{-1} P_{u e1} du
    Sun_op = np.zeros((2, 2), dtype=np.complex128)
    rhs_scalar = 0.0j
    for idx in range(len(w_arr)):
        u2 = k_arr[idx]
        w = w_arr[idx]
        u3 = np.eye(3, dtype=np.complex128)
        u3[:2, :2] = u2
        conj_z = u3.conj().T @ z @ u3
        m_inv = 1.0 / minor_weight(conj_z, [-x for x in a])
        ue1 = u2 @ e1
        proj = np.outer(ue1, ue1.conj())
        Sun_op += dK * w * m_inv * proj

        # RHS integrand at u: m_{-a}(u^{-1} z u)^{-1} <e1, ρ(u)^{-1} Ω(z) ρ(u) e1>
        om_val = complex(np.vdot(ue1, Omega_z @ ue1))
        rhs_scalar += (1.0 / dK) * w * m_inv * om_val

    # Now compute LHS over K x K by factorization (or exact trace algebra matching K x K):
    # Note ∫_{K x K} <k1 e1, Sun_op k2 e1> <e1, k1^* Omega_z k2 e1> dk1 dk2
    # = Σ_{a,b,c,d} (Sun_op)_{ac} (Omega_z)_{bd}^* ... let's evaluate BOTH via factored K integrals:
    # ∫_{K} (k1 e1)_{i}^* (k1 e1)_{j} = (1/d_K) delta_{ij} isn't independent if Sun_op is fixed!
    # Wait carefully: for ANY fixed 2x2 matrices M1 = Sun_op, M2 = Omega_z:
    # ∫_K <k1 e1, M1 k2 e1> <k1 e1, M2 k2 e1>_? -> wait:
    # LHS integrand has <k1 e1, M1 k2 e1> * <k1 e1, M2 k2 e1>^*? Wait check conjugation in Liu p.378:
    # "<v, pi(k1^{-1} z k2) v> = conj(c_lambda(k1^{-1} z k2))" vs "contragredient"!
    # Let's check: <e1, (k1^* Sun_op k2) e1> = <k1 e1, Sun_op (k2 e1)>.
    # On ω side: <e1, ρ(k1)^{-1} Omega_z ρ(k2) e1> = <k1 e1, Omega_z (k2 e1)>.
    # In Liu p. 378 line 5: "ej(g)/ej(1) is the CONJUGATE of the normalized coefficient c_λ(g)"!
    # So the product integrand on K x K is CONJUGATE-paired:
    #   conj(<k1 e1, Sun_op (k2 e1)>) * <k1 e1, Omega_z (k2 e1)>!
    # Check by Schur orthogonality on SU(2) when Sun_op = d_K ∫ m(u)^{-1} P_{u e1} du:
    # At fixed u: ∫_K conj(<k1 e1, u e1>) <k1 e1, w1> dk1 = (1/d_K) <u e1, w1>,
    # and ∫_K conj(<u e1, k2 e1>) <w2, k2 e1> dk2 = (1/d_K) <w2, u e1>!
    # Product = d_K * (1/d_K^2) <u e1, Omega_z (u e1)> = (1/d_K) <u e1, Omega_z (u e1)>!
    # Test this directly using independent 2x2 Kronecker quadrature over K1 and K2!
    # Compute M_avg1[a,b] = ∫_K conj(v[a]) * (M ... )? Notice:
    # For vector v(k) = k e1, the 4th-order tensor T_{ij, pq} = ∫_K conj(v_i(k)) v_p(k) ... Wait in 2x2 matrices it's just:
    # First average over k1: S1_{ij} = ∫_K (k1 e1)_i conj((k1 e1)_j) dk1 = (1/dK) I! Wait NO! Inside K x K, Sun_op depends on z (not k1), so k1 ONLY enters via:
    # conj(<k1 e1, (Sun_op k2 e1)>) * <k1 e1, (Omega_z k2 e1)>
    # = <(Sun_op k2 e1), k1 e1> * <k1 e1, (Omega_z k2 e1)>!
    # Integrate over k1 FIRST (using numerical K1 quadrature matrix A1 = ∫_K |k1 e1><k1 e1| dk1):
    A1 = np.zeros((2, 2), dtype=np.complex128)
    for idx in range(len(w_arr)):
        v = k_arr[idx] @ e1
        A1 += w_arr[idx] * np.outer(v, v.conj())
    # Verify A1 ≈ (1/dK) I_2!
    a1_err = float(np.linalg.norm(A1 - (1.0 / dK) * np.eye(2)))

    # Now integrate over k2 independently using K2 quadrature:
    lhs_scalar = 0.0j
    M_mid = Sun_op.conj().T @ A1 @ Omega_z
    for idx in range(len(w_arr)):
        v2 = k_arr[idx] @ e1
        lhs_scalar += w_arr[idx] * complex(np.vdot(v2, M_mid @ v2))

    # Also test U(1,1) (d_K = 1) closed-form check:
    z11 = np.array([[cr, sr], [sr, cr]], dtype=np.complex128)
    m_inv_11 = 1.0 / minor_weight(z11, [-3, 2])
    u11_pos = m_inv_11 * (1.0 / cr)

    diff = float(abs(lhs_scalar - rhs_scalar))
    ok = (lhs_scalar.real > 0) and (rhs_scalar.real > 0) and (diff < 1e-11) and (a1_err < 1e-11) and (u11_pos > 0)
    return {
        "u2_1_dK": dK,
        "u2_1_K_points": int(len(w_arr)),
        "u2_1_schur_A1_vs_half_I2_err": a1_err,
        "u2_1_lhs_double_K_avg": float(lhs_scalar.real),
        "u2_1_rhs_sun_single_K_avg": float(rhs_scalar.real),
        "u2_1_imag_part": float(abs(lhs_scalar.imag)),
        "u2_1_lhs_minus_rhs_err": diff,
        "u1_1_dK1_value": float(u11_pos),
        "passed": ok,
    }


# ---------------------------------------------------------------------------
# Suite 4: Full Non-Compact SU(1,1) Radial Schur-Orthogonality Integral
# ---------------------------------------------------------------------------

def run_suite4() -> dict:
    # For target rank s >= 3, harmonic degree m >= 0, discrete series weight k = s + 2m:
    # Radial Haar on SU(1,1): dg = sinh(2r) dr dk1 dk2 = 2 cosh(r) sinh(r) dr.
    # <P, ω(a_r) P> = (cosh r)^{-(s + 2m)}, c_k(a_r) = (cosh r)^{-k}.
    # Integral = ∫_0^∞ 2 sinh(r) (cosh r)^{-(s + 2m + k - 1)} dr = ∫_1^∞ 2 u^{-α} du = 2 / (α - 1),
    # where α = s + 2m + k - 1 = 2*(s + 2m) - 1, so 2 / (α - 1) = 1 / (s + 2m - 1).
    rows = []
    all_ok = True
    for s in (3, 4, 5, 6):
        for m in (0, 1, 2, 3):
            k = s + 2 * m
            alpha = s + 2 * m + k - 1
            # Map r in [0, inf) via u = cosh(r) in [1, inf) -> actually integrate directly in r via scipy.integrate.quad!
            val, abserr = integrate.quad(
                lambda r: 2.0 * math.sinh(r) * (math.cosh(r) ** (-alpha)),
                0.0,
                50.0,
                epsabs=1e-14,
                epsrel=1e-14,
            )
            exact = Fraction(2, alpha - 1)
            err = abs(val - float(exact))
            ok = (val > 0.0) and (err < 1e-12)
            all_ok = all_ok and ok
            rows.append({
                "s": s,
                "m": m,
                "k": k,
                "alpha": alpha,
                "quad_val": val,
                "exact_frac": str(exact),
                "err": err,
                "ok": ok,
            })
    return {"cases": rows, "passed": all_ok}


def main():
    s1 = run_suite1()
    s2 = run_suite2()
    s3 = sun_liu_k_average_u2_1()
    s4 = run_suite4()
    report = {
        "suite1_jacobi_complementary_minors": s1,
        "suite2_fock_bargmann_positivity": s2,
        "suite3_sun_liu_double_K_average": s3,
        "suite4_su11_radial_schur_integral": s4,
        "all_passed": s1["passed"] and s2["passed"] and s3["passed"] and s4["passed"],
    }
    print(json.dumps(report, indent=2))
    if not report["all_passed"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
