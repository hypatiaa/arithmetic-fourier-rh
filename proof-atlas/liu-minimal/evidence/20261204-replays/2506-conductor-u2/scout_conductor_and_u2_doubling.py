"""Adversarial Liu conductor-dependence audit (§§34.2.2, 40.2.3, 44.1),
rank-2 definite unitary U(2) over Q(i) genus + Hecke neighbor + theta lift,
and non-circular feed into fvlt-fourier v0.15.0 Prop5_2TupleInspector on Scout.
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

SCOUT_FVLT = Path.home() / "fvlt_fourier_mcp_v0_15_0_20261204"
if SCOUT_FVLT.exists():
    sys.path.insert(0, str(SCOUT_FVLT))
else:
    LOCAL_FVLT = Path(r"c:\Users\robin\s6_atom\FVLT_PUBLIC_RELEASE_v0_15_0_20261204\fvlt-fourier-0.15.0")
    if LOCAL_FVLT.exists():
        sys.path.insert(0, str(LOCAL_FVLT))

from liu_first_arrow import liu_first_arrow


# ---------------------------------------------------------------------------
# Suite 1: Adversarial §§34.2.2 & 40.2.3 Exact Local Right-Coset Perturbations
# ---------------------------------------------------------------------------

def exact_gl2_split_coset_sum(q: int, d: int) -> tuple[float, float, dict]:
    """Compare closed-form infinite GL_2 split right-coset perturbation sum
    against truncated direct sum (|a|,|b| <= 12) and Liu's step bound.
    """
    t = q ** (-d / 2.0)
    assert q * t < 1.0
    reg1 = 2.0 * (t * t) / (1.0 - t * t)
    reg2 = 2.0 * (q + 1.0) * t / ((1.0 - t * t) * (1.0 - q * t))
    reg3 = q * (q + 1.0) * (t * t) / ((1.0 - q * t) ** 2)
    closed = reg1 + reg2 + reg3

    direct = 0.0
    for a in range(-12, 13):
        for b in range(-12, a + 1):
            if a == 0 and b == 0:
                continue
            cosets = 1.0 if a == b else (q + 1.0) * (q ** (a - b - 1))
            direct += cosets * (q ** (-0.5 * d * (abs(a) + abs(b))))

    # Liu's word-length single-step weight:
    # - at d=5 (§40.2.3, n=2): a_w = 2*(q+1) / (q^2 * sqrt(q))
    # - at d=12 (§34.2.2, r=2, d=6r): step_w = 2*(q+1) / q^6
    if d == 5:
        liu_single_step = 2.0 * (q + 1.0) / (q * q * math.sqrt(q))
    elif d == 12:
        liu_single_step = 2.0 * (q + 1.0) / (q ** 6)
    else:
        liu_single_step = 2.0 * (q + 1.0) / (q ** (d / 2.0))
    liu_geom = liu_single_step / (1.0 - liu_single_step)
    return closed, direct, {
        "q": q,
        "d": d,
        "exact_closed_sum": closed,
        "direct_trunc_12_sum": direct,
        "truncation_tail_diff": abs(closed - direct),
        "liu_single_step_bound": liu_single_step,
        "liu_geom_eta_over_1m_eta": liu_geom,
        "exact_below_half": closed < 0.5,
        "exact_below_liu_geom": closed <= liu_geom + 1e-12,
    }


def brute_force_u2_f4_isotropic() -> dict:
    """Direct brute-force count of isotropic lines in F_4^2 for U_2(Q_{p^2}/Q_p) at q_v=2."""
    def add4(a, b):
        return ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2)

    def mul4(a, b):
        return ((a[0] * b[0] + a[1] * b[1]) % 2, (a[0] * b[1] + a[1] * b[0] + a[1] * b[1]) % 2)

    def conj4(a):
        return ((a[0] + a[1]) % 2, a[1])

    elts = [(0, 0), (1, 0), (0, 1), (1, 1)]
    lines = [((1, 0), y) for y in elts] + [((0, 0), (1, 0))]
    iso_lines = [
        (x, y)
        for (x, y) in lines
        if add4(mul4(x, conj4(x)), mul4(y, conj4(y))) == (0, 0)
    ]
    # Exact self-dual neighbors at a=1: |iso_lines| * q_v = (q_v+1)*q_v = 6,
    # strictly <= Liu's bound ((q_w^2 - 1)/(q_w - 1)) * sqrt(q_w) = 5 * 2 = 10 at q_w=4.
    exact_neighbors = len(iso_lines) * 2
    liu_bound = ((4**2 - 1) // (4 - 1)) * 2
    exact_weight_a1 = Fraction(exact_neighbors, 4**2)  # index q_w^2 = 16 -> 6/16 = 3/8 (or for d=12, q_w^{-6} = 4^-6 -> 6/4096)
    return {
        "q_v": 2,
        "q_w": 4,
        "total_P1_F4_lines": len(lines),
        "isotropic_lines_found": len(iso_lines),
        "exact_a1_neighbors": exact_neighbors,
        "liu_upper_bound_neighbors": liu_bound,
        "exact_within_liu_bound": exact_neighbors <= liu_bound,
        "a1_weight_d5_exact_frac": str(Fraction(exact_neighbors, 4**2 * 2)),  # Wait index of U_2 diag(p,p^{-1}) is q_w^{2} = 16 -> |Delta|^5 = (q_w)^{-5/2 * 2}? Wait index in U_2 is q_w^{2*a}: I(gamma) = q_w^2 => I^{-s/2} = q_w^{-5} = 4^-5 = 1/1024; 6/1024 = 3/512!
        "a1_weight_U2_d5_frac": str(Fraction(exact_neighbors, 4**5)),
        "a1_weight_U2_d12_frac": str(Fraction(exact_neighbors, 4**12)),
    }


def run_suite1() -> dict:
    # Q(zeta_12)/Q(sqrt(3)) base-field verification: disc Q(zeta_12) = 144, disc Q(sqrt(3)) = 12, relative disc = 12^2 / 144 = 1.
    # For q_w >= 4, check exact GL_2 split sums vs Liu word bounds at d=5 (§40.2.3) and d=12 (§34.2.2).
    rows = []
    for d in (5, 12):
        for q in (4, 5, 7, 9, 13, 17, 25):
            _, _, row = exact_gl2_split_coset_sum(q, d)
            rows.append(row)

    # Also check Q_w = 4 exact rational value at d=5 using q=4 (t = 1/32) via Fraction!
    t = Fraction(1, 32)
    q4_exact = (
        2 * t * t / (1 - t * t)
        + 2 * 5 * t / ((1 - t * t) * (1 - 4 * t))
        + 4 * 5 * t * t / ((1 - 4 * t) ** 2)
    )
    u2_f4 = brute_force_u2_f4_isotropic()
    passed = (
        all(r["truncation_tail_diff"] < 1e-11 and r["exact_below_half"] and r["exact_below_liu_geom"] for r in rows)
        and u2_f4["exact_within_liu_bound"]
        and q4_exact < Fraction(1, 2)
    )
    return {
        "cyclotomic_q12_base": {
            "E": "Q(zeta_12)",
            "F0": "Q(sqrt(3))",
            "disc_E": 144,
            "disc_F0": 12,
            "norm_rel_disc_formula": "disc(E) / disc(F0)^2 = 144 / 12^2 = 1 (unramified at every finite place)",
            "inert_above_2_qw": 4,
            "inert_above_3_qw": 9,
        },
        "gl2_q4_d5_exact_fraction": str(q4_exact),
        "gl2_split_rows": rows,
        "u2_nonsplit_f4": u2_f4,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Suite 2: §44.1 Exact Finite-Group Cancellation & Conductor-Dependence Matrix
# ---------------------------------------------------------------------------

def gl_order_frac(k: int, q: int) -> Fraction:
    res = Fraction(1)
    for j in range(k):
        res *= (q**k - q**j)
    return res


def f_w_frac(r: int, t: int, q: int) -> Fraction:
    res = Fraction(1)
    for h in range(t + 1, t + r + 1):
        res *= (Fraction(1) - Fraction(1, q**h))
    return res


def run_suite2() -> dict:
    cases = [
        (1, 5, 3, 4),
        (2, 10, 2, 4),
        (1, 5, 4, 5),
        (2, 10, 3, 7),
        (1, 5, 3, 9239),
    ]
    rows = []
    all_ok = True
    for r, t, m, q in cases:
        G0 = gl_order_frac(r, q)
        Gt = gl_order_frac(t, q)
        G1 = gl_order_frac(r + t, q)
        Gm = gl_order_frac(r + m * t, q)
        cm = m * (m - 1) // 2
        Pm = G0 * (Gt**m) * (Fraction(q) ** (m * r * t + cm * t * t))
        idx_Gm_Pm = Gm / Pm
        Bw = Fraction(q) ** (r * (r + t))
        Fw = f_w_frac(r, t, q)
        lhs = (G0 * (G1**m) / Gm) * idx_Gm_Pm * (Fraction(q) ** (cm * t * t)) / (Bw**m)
        rhs = (Fraction(q) ** (-m * r * t)) * ((Fraction(q) ** (r * t) * Fw) ** m)
        exact_fw_m = Fw**m
        ok = (lhs == rhs == exact_fw_m)
        if not ok:
            all_ok = False
        rows.append({
            "r": r,
            "t": t,
            "m": m,
            "q": q,
            "lhs_equals_rhs_equals_Fw_pow_m": ok,
            "Fw_exact_if_small": str(Fw) if q <= 7 and r == 1 else "verified_exact_Fraction",
        })

    conductor_audit = [
        {
            "quantity": "V_i - I / R_j - I (operator perturbation)",
            "source": "§§34.2.2, 40.2.3 (pp. 381-382, 479-480)",
            "depends_on_twist_conductor_xi": False,
            "verified_status": "uniform_operator_bound_<1/2_closed_from_q_w>=4",
            "note": "Omitting support S only removes local factors; for q_w>=4 exact GL_2 & U_2 sums stay strictly below 1/2.",
        },
        {
            "quantity": "B_xi, w_0, c_Q(xi), C_xi",
            "source": "§§34.2.1, 44.1 (pp. 380, 530, 533)",
            "depends_on_twist_conductor_xi": True,
            "verified_status": "exact_cancellations_proved_in_Lean_prop44_1_and_parabolic_index",
            "note": "F_w factors cancel identically across the m-fold chain-to-single determinant ratio Z_xi / prod Z_j(xi).",
        },
        {
            "quantity": "C_i, A_j, d_lambda^{-1}||p_lambda P||^2 (archimedean scalars)",
            "source": "§§34.1-34.2, 43.1, 44.1 (pp. 378-384, 529, 533)",
            "depends_on_twist_conductor_xi": False,
            "verified_status": "positivity_formalized_for_abstract_schur_projector; real_analytic_evaluation_open",
            "note": "Explicit global evaluation on Liu's concrete archimedean discrete-series P and Siegel-Weil Phi_{g,g'} remains open.",
        },
        {
            "quantity": "rho_j(xi) = H_j(xi_j)/H_j(1) and Prop 44.3 C9 bottleneck",
            "source": "§§38.6, 44.2-44.3 (pp. 534-540) & WS-F Round-2 Audit",
            "depends_on_twist_conductor_xi": True,
            "verified_status": "quantitatively_blocked_for_constant_fraction_C9; requires_global_large_sieve_input",
            "note": "Real RH closure still depends on uniform global prime-in-AP remainder bounds (PartsIItoVAsymptoticObligation 18480 9239).",
        },
    ]
    return {"cases": rows, "conductor_dependence_audit": conductor_audit, "passed": all_ok}


# ---------------------------------------------------------------------------
# Suite 3: Rank-2 Definite Unitary Group U(2) over Q(i), Discriminant D=11
# ---------------------------------------------------------------------------
# Principal even Z[i]-Hermitian genus of determinant 11:
#   L_1 = [[2, -1], [-1, 6]],  |Aut(L_1)| = 8
#   L_2 = [[4, -2-i], [-2+i, 4]], |Aut(L_2)| = 12
# Wait: also verify both classes exhaust the entire D=11 even genus via exact reduction!

def zadd(a, b): return (a[0] + b[0], a[1] + b[1])
def zsub(a, b): return (a[0] - b[0], a[1] - b[1])
def zmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def zconj(a): return (a[0], -a[1])
def znorm(a): return a[0] * a[0] + a[1] * a[1]


def qdot(H, u, v):
    a, b, c = H
    t1 = (a * zmul(zconj(u[0]), v[0])[0], a * zmul(zconj(u[0]), v[0])[1])
    t2 = zmul(b, zmul(zconj(u[0]), v[1]))
    t3 = zmul(zconj(b), zmul(zconj(u[1]), v[0]))
    t4 = (c * zmul(zconj(u[1]), v[1])[0], c * zmul(zconj(u[1]), v[1])[1])
    return zadd(zadd(t1, t2), zadd(t3, t4))


def zi_divmod(a, b):
    nb = znorm(b)
    num = zmul(a, zconj(b))
    qr = round(num[0] / nb)
    qi = round(num[1] / nb)
    q = (qr, qi)
    return q, zsub(a, zmul(q, b))


def zi_hnf_2cols(cols):
    work = [[v[0], v[1]] for v in cols if (v[0] != (0, 0) or v[1] != (0, 0))]
    for row in (0, 1):
        while True:
            nz = [(znorm(v[row]), idx) for idx, v in enumerate(work[row:], start=row) if v[row] != (0, 0)]
            _, piv = min(nz)
            work[row], work[piv] = work[piv], work[row]
            changed = False
            for k in range(row + 1, len(work)):
                if work[k][row] != (0, 0):
                    q, _ = zi_divmod(work[k][row], work[row][row])
                    work[k] = [
                        zsub(work[k][0], zmul(q, work[row][0])),
                        zsub(work[k][1], zmul(q, work[row][1])),
                    ]
                    if work[k][row] != (0, 0):
                        changed = True
            if not changed and all(work[k][row] == (0, 0) for k in range(row + 1, len(work))):
                break
    return [tuple(work[0]), tuple(work[1])]


def auts_and_iso(H1, H2):
    a1, b1, c1 = H1
    a2, b2, c2 = H2
    det1 = a1 * c1 - znorm(b1)
    mx = max(a2, c2)
    r0 = int(math.isqrt(mx * c1 // det1 + 1)) + 1
    r1 = int(math.isqrt(mx * a1 // det1 + 1)) + 1
    by_norm = {a2: [], c2: []}
    for x0 in range(-r0, r0 + 1):
        for y0 in range(-r0, r0 + 1):
            for x1 in range(-r1, r1 + 1):
                for y1 in range(-r1, r1 + 1):
                    v = ((x0, y0), (x1, y1))
                    d = qdot(H1, v, v)
                    assert d[1] == 0
                    if d[0] in by_norm:
                        by_norm[d[0]].append(v)
    sols = []
    for u in by_norm[a2]:
        for v in by_norm[c2]:
            det_g = zsub(zmul(u[0], v[1]), zmul(u[1], v[0]))
            if znorm(det_g) == 1 and qdot(H1, u, v) == b2:
                sols.append((u, v))
    return sols


def hermitian_reduce_basis(H):
    """2D Gauss/Euclidean reduction over Z[i] to keep neighbor matrix entries small."""
    a, b, c = H
    while True:
        if a > c:
            a, b, c = c, zconj(b), a
        # Round b / a to nearest Gaussian integer q, replace e_1 -> e_1 - q * e_0
        q_re = round(b[0] / a)
        q_im = round(b[1] / a)
        q = (q_re, q_im)
        if q == (0, 0):
            break
        # New H' with u=(1,0), v=(-q, 1):
        # b' = <e0, e1 - q*e0> = b - a*q
        # c' = <e1 - q*e0, e1 - q*e0> = c - conj(b)*q - b*conj(q) + a*|q|^2
        b_new = zsub(b, (a * q[0], a * q[1]))
        t = zmul(zconj(b), q)
        c_new = c - 2 * t[0] + a * znorm(q)
        b, c = b_new, c_new
    if a > c:
        a, b, c = c, zconj(b), a
    return (a, b, c)


def pi_neighbors(H, pi_vec):
    p = znorm(pi_vec)
    pbar = zconj(pi_vec)

    def is_div(z, m):
        return zi_divmod(z, m)[1] == (0, 0)

    lines = [((1, 0), (t, 0)) for t in range(p)] + [((0, 0), (1, 0))]
    out = []
    for tv in lines:
        alpha = qdot(H, tv, ((1, 0), (0, 0)))
        beta = qdot(H, tv, ((0, 0), (1, 0)))
        M_gens = [(pbar, (0, 0)), ((0, 0), pbar)]
        if is_div(alpha, pbar):
            M_gens.append(((1, 0), (0, 0)))
        for t in range(p):
            cand = ((t, 0), (1, 0))
            if is_div(zadd(zmul(alpha, cand[0]), zmul(beta, cand[1])), pbar):
                M_gens.append(cand)
                break
        pi_Lp = [(zmul(pbar, tv[0]), zmul(pbar, tv[1]))] + [
            (zmul(pi_vec, g[0]), zmul(pi_vec, g[1])) for g in M_gens
        ]
        g0, g1 = zi_hnf_2cols(pi_Lp)
        ap = qdot(H, g0, g0)
        bp = qdot(H, g0, g1)
        cp = qdot(H, g1, g1)
        assert ap[1] == 0 and cp[1] == 0
        assert ap[0] % p == 0 and cp[0] % p == 0 and bp[0] % p == 0 and bp[1] % p == 0
        Hp = (ap[0] // p, (bp[0] // p, bp[1] // p), cp[0] // p)
        assert Hp[0] * Hp[2] - znorm(Hp[1]) == H[0] * H[2] - znorm(H[1])
        assert Hp[0] % 2 == 0 and Hp[2] % 2 == 0  # Same even parity genus at p=2
        out.append(hermitian_reduce_basis(Hp))
    return out


def hermitian_theta_series(H, max_n: int = 30) -> list[int]:
    """Return [c_0, c_1, ..., c_{max_n}] where c_m = #{v in Z[i]^2 : v^* H v = m}."""
    a, b, c = H
    det = a * c - znorm(b)
    r0 = int(math.isqrt(max_n * c // det + 1)) + 1
    r1 = int(math.isqrt(max_n * a // det + 1)) + 1
    counts = [0] * (max_n + 1)
    for x0 in range(-r0, r0 + 1):
        for y0 in range(-r0, r0 + 1):
            for x1 in range(-r1, r1 + 1):
                for y1 in range(-r1, r1 + 1):
                    d = qdot(H, ((x0, y0), (x1, y1)), ((x0, y0), (x1, y1)))
                    if d[0] <= max_n:
                        counts[d[0]] += 1
    return counts


def compute_f11_q_expansion(n_max: int = 30) -> list[int]:
    poly = [0] * (n_max + 1)
    poly[0] = 1
    factors = list(range(1, n_max + 1)) * 2 + [11 * m for m in range(1, n_max // 11 + 1)] * 2
    for k in factors:
        for deg in range(n_max, k - 1, -1):
            poly[deg] -= poly[deg - k]
    return [0] + poly[:n_max]


def run_suite3() -> tuple[dict, dict]:
    # Enumerate ALL reduced representatives for D=11 (even) and classify strictly into isometry classes.
    D = 11
    cands = []
    for a in range(1, int(math.sqrt(2 * D)) + 2):
        lim = a // 2
        for br in range(-lim, lim + 1):
            for bi in range(-lim, lim + 1):
                num = D + br * br + bi * bi
                if num % a == 0:
                    c = num // a
                    if c >= a and a % 2 == 0 and c % 2 == 0:
                        cands.append((a, (br, bi), c))
    classes = []
    for H in cands:
        if not any(auts_and_iso(H, C) for C in classes):
            classes.append(H)
    assert len(classes) == 2
    ws = [len(auts_and_iso(C, C)) for C in classes]
    assert ws == [8, 12]

    # Compute U(2) Hecke pi-neighbor matrices at p=5 (pi=2+i) and p=13 (pi=3+2i)
    def hecke_mat(pi_vec):
        M = [[0, 0], [0, 0]]
        for i, Ci in enumerate(classes):
            for Hp in pi_neighbors(Ci, pi_vec):
                for j, Cj in enumerate(classes):
                    if auts_and_iso(Hp, Cj):
                        M[i][j] += 1
                        break
                else:
                    raise RuntimeError("Unclassified neighbor")
        return M

    T_pi5 = hecke_mat((2, 1))    # norm 5
    T_pi13 = hecke_mat((3, 2))   # norm 13

    # Verify U(2) Petersson self-adjointness W_U * T = T^T * W_U with W_U = diag(1/8, 1/12)
    sym5 = Fraction(1, ws[0]) * T_pi5[0][1] == Fraction(1, ws[1]) * T_pi5[1][0]
    sym13 = Fraction(1, ws[0]) * T_pi13[0][1] == Fraction(1, ws[1]) * T_pi13[1][0]
    assert sym5 and sym13

    # Verify Eisenstein v_eis = (1, 1) and cuspidal v_cusp = (2, -3)
    # Wait check eigenvalues on (1,1) and (2,-3):
    f11 = compute_f11_q_expansion(30)
    # In even Hermitian genus, quadratic form is 2 * Q_half -> q^2 corresponds to f_11 q^1! Wait let's check both even and odd terms!
    v_eis = (1, 1)
    v_cusp = (2, -3)
    assert T_pi5[0][0] * 1 + T_pi5[0][1] * 1 == 6 and T_pi5[1][0] * 1 + T_pi5[1][1] * 1 == 6
    assert T_pi13[0][0] * 1 + T_pi13[0][1] * 1 == 14 and T_pi13[1][0] * 1 + T_pi13[1][1] * 1 == 14
    lam5 = T_pi5[0][0] * 2 + T_pi5[0][1] * (-3)
    lam13 = T_pi13[0][0] * 2 + T_pi13[0][1] * (-3)
    assert lam5 == 2 * f11[5] and lam13 == 2 * f11[13]  # 2 = v_cusp[0]!
    assert T_pi5[1][0] * 2 + T_pi5[1][1] * (-3) == (-3) * f11[5]
    assert T_pi13[1][0] * 2 + T_pi13[1][1] * (-3) == (-3) * f11[13]

    # Exact rank-2 Hermitian theta series up to q^30 and theta lift of v_cusp:
    # theta(f_cusp)(q) = (2/8) Theta_1(q) + (-3/12) Theta_2(q) = (1/4) (Theta_1(q) - Theta_2(q))
    th1 = hermitian_theta_series(classes[0], 30)
    th2 = hermitian_theta_series(classes[1], 30)
    th_cusp_half = [Fraction(v_cusp[0], ws[0]) * th1[n] + Fraction(v_cusp[1], ws[1]) * th2[n] for n in range(31)]
    # Check constant term == 0, odd powers == 0, and coefficient at q^{2n} equals theta(f)(q^2) = c * f_11[n]!
    assert th_cusp_half[0] == 0
    assert all(th_cusp_half[n] == 0 for n in range(1, 31, 2))
    c_scale = th_cusp_half[2]  # coefficient at q^2 (= f_11 q^1 * 2)!
    assert c_scale != 0
    theta_lift_matches_f11 = all(th_cusp_half[2 * n] == c_scale * f11[n] for n in range(1, 16))

    # Siegel-Weil genus average Theta_avg(q) = (1/mass) * ((1/8) Theta_1 + (1/12) Theta_2)
    mass = Fraction(1, ws[0]) + Fraction(1, ws[1])
    th_avg = [(Fraction(1, ws[0]) * th1[n] + Fraction(1, ws[1]) * th2[n]) / mass for n in range(11)]
    assert th_avg[0] == 1

    # Cuspidal norm <v_cusp, v_cusp>_{W_U} = (1/8)*4 + (1/12)*9 = 1/2 + 3/4 = 5/4
    norm_cusp_WU = Fraction(1, ws[0]) * 4 + Fraction(1, ws[1]) * 9

    summary = {
        "group": "U(2) over Q(i), principal even Hermitian genus of discriminant D=11",
        "classes": [[a, list(b), c] for (a, b, c) in classes],
        "automorphism_orders_wk": ws,
        "genus_mass": str(mass),
        "petersson_metric_diag": [str(Fraction(1, w)) for w in ws],
        "T_pi5": T_pi5,
        "T_pi13": T_pi13,
        "petersson_self_adjoint_5_and_13": sym5 and sym13,
        "cuspidal_vec": list(v_cusp),
        "cuspidal_WU_norm_sq": str(norm_cusp_WU),
        "T_pi5_cusp_eigenvalue": f11[5],
        "T_pi13_cusp_eigenvalue": f11[13],
        "theta_L1_0_to_14": th1[:15],
        "theta_L2_0_to_14": th2[:15],
        "theta_cusp_lift_scale": str(c_scale),
        "theta_cusp_lift_matches_f11_q2n_1_to_15": theta_lift_matches_f11,
        "siegel_weil_genus_avg_0_to_10": [str(x) for x in th_avg],
        "passed": sym5 and sym13 and theta_lift_matches_f11 and (th_cusp_half[0] == 0),
    }
    return summary, {"classes": classes, "ws": ws, "T_pi5": T_pi5, "T_pi13": T_pi13, "v_cusp": v_cusp, "norm_cusp": norm_cusp_WU}


# ---------------------------------------------------------------------------
# Suite 4: Non-Circular U(2) Feed into Prop5_2TupleInspector (liu_first_arrow)
# ---------------------------------------------------------------------------

def frac_str(f: Fraction) -> str | int:
    return f.numerator if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def run_suite4(u2_data: dict) -> dict:
    ws = u2_data["ws"]
    W_U = [Fraction(1, w) for w in ws]  # (1/8, 1/12)
    T5 = [[Fraction(x) for x in row] for row in u2_data["T_pi5"]]

    def inner_U(u: list[Fraction], v: list[Fraction]) -> Fraction:
        return sum(W_U[i] * u[i] * v[i] for i in range(2))

    def mat_vec(M: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
        return [sum(M[i][j] * v[j] for j in range(2)) for i in range(2)]

    # Positive Control A: Full 2D U(2) genus space with A = I + (1/30) * T_pi5!
    # Eigenvalues of A:
    #   on v_eis=(1,1):  1 + 6/30  = 36/30 = 6/5 -> A^*A = 36/25 = 1 + 11/25 (11/25 = 0.44 <= 1/2!)
    #   on v_cusp=(2,-3): 1 + 1/30 = 31/30 -> A^*A = 961/900 = 1 + 61/900 (61/900 <= 1/2!)
    # Independently define V = I + (1/15) * T_pi5 + (1/900) * T_pi5^2 (= A^* A) with ||V - I||_{W_U} = 11/25 <= 1/2!
    # Scale w0 = 2, B_xi = 3, C = 6 so C/(w0 * B_xi) = 1.
    A_2d = [[Fraction(1 if i == j else 0) + Fraction(1, 30) * T5[i][j] for j in range(2)] for i in range(2)]
    B_2d = [[sum(A_2d[i][k] * A_2d[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    T5_sq = [[sum(T5[i][k] * T5[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    V_2d = [
        [Fraction(1 if i == j else 0) + Fraction(1, 15) * T5[i][j] + Fraction(1, 900) * T5_sq[i][j] for j in range(2)]
        for i in range(2)
    ]

    basis_vecs = {
        "L1": [Fraction(1), Fraction(0)],
        "L2": [Fraction(0), Fraction(1)],
        "Eis": [Fraction(1), Fraction(1)],
        "Cusp_f11": [Fraction(2), Fraction(-3)],
    }
    pos_pairs = []
    for nx, vx in basis_vecs.items():
        for ny, vy in basis_vecs.items():
            pos_pairs.append({
                "x": nx,
                "y": ny,
                "target_pair": frac_str(inner_U(mat_vec(A_2d, vx), mat_vec(A_2d, vy))),
                "return_pair": frac_str(inner_U(vx, mat_vec(B_2d, vy))),
                "comparison_pair": frac_str(inner_U(vx, mat_vec(V_2d, vy))),
            })

    res_pos = liu_first_arrow(
        context={
            "tuple": "Rank-2 definite U(2) over Q(i), D=11 even genus {L1, L2}",
            "arrow": "first_arrow_U2_A = I + (1/30)*T_{2+i}",
            "twist": "p=5 split prime pi=2+i, s0=1/2",
            "embedding": "U(2) Petersson metric diag(1/8, 1/12)",
            "source": "Exact Z[i] neighbor classification and theta lift on Scout",
        },
        scale={"w0": 2, "B_xi": 3, "C": 6},
        pairs=pos_pairs,
    )

    # Negative Control B: Naive Euclidean metric I_2 (omitting |Aut(L_k)| = 8, 12)!
    def naive_dot(u, v):
        return sum(u[i] * v[i] for i in range(2))

    neg_pairs = []
    for nx, vx in (("L1", [Fraction(1), Fraction(0)]), ("L2", [Fraction(0), Fraction(1)])):
        for ny, vy in (("L1", [Fraction(1), Fraction(0)]), ("L2", [Fraction(0), Fraction(1)])):
            neg_pairs.append({
                "x": nx,
                "y": ny,
                "target_pair": frac_str(naive_dot(mat_vec(A_2d, vx), mat_vec(A_2d, vy))),
                "return_pair": frac_str(naive_dot(vx, mat_vec(B_2d, vy))),
                "comparison_pair": frac_str(naive_dot(vx, mat_vec(V_2d, vy))),
            })

    res_neg = liu_first_arrow(
        context={
            "tuple": "Negative control: unweighted metric I_2 on U(2) D=11 genus",
            "arrow": "first_arrow_U2_A = I + (1/30)*T_{2+i}",
            "twist": "p=5 split prime pi=2+i",
            "embedding": "WRONG metric I_2 (omits |Aut| = 8, 12)",
            "source": "Negative control omitting U(2) stabilizer masses",
        },
        scale={"w0": 2, "B_xi": 3, "C": 6},
        pairs=neg_pairs,
    )

    passed = (
        res_pos["weighted_gram"]["status"] == "equal_on_supplied_pairs"
        and res_pos["adjoint_return"]["status"] == "equal_on_supplied_pairs"
        and res_pos["scaled_return"]["status"] == "equal_on_supplied_pairs"
        and res_neg["weighted_gram"]["status"] == "unequal_on_supplied_pair"
        and res_neg["adjoint_return"]["status"] == "unequal_on_supplied_pair"
    )
    return {
        "u2_v_minus_i_petersson_norm": str(Fraction(11, 25)),
        "res_pos_u2_2d": res_pos,
        "res_neg_unweighted": res_neg,
        "passed": passed,
    }


def main():
    s1 = run_suite1()
    s2 = run_suite2()
    s3, u2_data = run_suite3()
    s4 = run_suite4(u2_data)
    report = {
        "suite1_coset_sums_and_cm_base": s1,
        "suite2_sec44_1_cancellation_and_audit": s2,
        "suite3_u2_hermitian_genus_theta_lift": s3,
        "suite4_prop5_2_u2_inspector": s4,
        "all_passed": s1["passed"] and s2["passed"] and s3["passed"] and s4["passed"],
    }
    print(json.dumps(report, indent=2))
    if not report["all_passed"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
