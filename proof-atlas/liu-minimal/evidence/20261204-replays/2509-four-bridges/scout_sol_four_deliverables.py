#!/usr/bin/env python3
"""
Computational verification suite for all four of Sol's deliverables
(FVLT_MOBIUS_BETTI_AUDIT_20261204/REPORT.md) on Scout.

Outputs deterministic UTF-8 JSON to scout_sol_four_deliverables.json.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
import pathlib
from typing import Dict, List, Tuple

import numpy as np


def factorize(n: int) -> Dict[int, int]:
    """Prime factorization n = prod p^e."""
    factors: Dict[int, int] = {}
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            c = 0
            while m % p == 0:
                m //= p
                c += 1
            factors[p] = c
        p += 1
    if m > 1:
        factors[m] = 1
    return factors


def moebius(n: int) -> int:
    if n == 1:
        return 1
    fac = factorize(n)
    for e in fac.values():
        if e >= 2:
            return 0
    return -1 if len(fac) % 2 else 1


def totient(n: int) -> int:
    res = n
    for p in factorize(n):
        res = (res // p) * (p - 1)
    return res


def divisors(n: int) -> List[int]:
    divs = [1]
    for p, e in sorted(factorize(n).items()):
        cur = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                cur.append(d * pe)
            pe *= p
        divs = cur
    return sorted(divs)


# ---------------------------------------------------------------------------
# Suite 1: §9.7x Divisor Helix Factorization Bridge
# ---------------------------------------------------------------------------
def p97_embed(N: int, d: int, w: float = 1.0) -> Tuple[float, float, float]:
    fac_N = factorize(N)
    primes = sorted(fac_N.keys())
    m = len(primes)
    fac_d = factorize(d)
    x = y = z = 0.0
    for i, p in enumerate(primes):
        n_i = fac_N[p] + 1
        e_i = fac_d.get(p, 0)
        phi_i = 2.0 * math.pi * i / m
        ang = w * (2.0 * math.pi * e_i / n_i) + phi_i
        x += (1.0 / n_i) * (math.cos(ang) - math.cos(phi_i))
        y += (1.0 / n_i) * (math.sin(ang) - math.sin(phi_i))
        z += e_i / n_i
    return (x, y, z)


def run_suite_1() -> dict:
    atoms = [12, 30, 60, 360, 720, 900]
    max_height_err = 0.0
    max_omega_err = 0
    max_hasse_disp_err = 0.0
    total_divisors_checked = 0
    total_covers_checked = 0

    for N in atoms:
        fac_N = factorize(N)
        primes = sorted(fac_N.keys())
        m = len(primes)
        divs = divisors(N)
        div_set = set(divs)
        for d in divs:
            total_divisors_checked += 1
            fac_d = factorize(d)
            px, py, pz = p97_embed(N, d)
            wh = sum(fac_d.get(p, 0) / (fac_N[p] + 1) for p in primes)
            max_height_err = max(max_height_err, abs(pz - wh))
            om_axes = sum(fac_d.get(p, 0) for p in primes)
            om_true = sum(fac_d.values())
            max_omega_err = max(max_omega_err, abs(om_axes - om_true))

            for j, p in enumerate(primes):
                if d * p in div_set:
                    total_covers_checked += 1
                    p1 = p97_embed(N, d)
                    p2 = p97_embed(N, d * p)
                    n_j = fac_N[p] + 1
                    e_j = fac_d.get(p, 0)
                    phi_j = 2.0 * math.pi * j / m
                    dx = (1.0 / n_j) * (
                        math.cos(2.0 * math.pi * (e_j + 1) / n_j + phi_j)
                        - math.cos(2.0 * math.pi * e_j / n_j + phi_j)
                    )
                    dy = (1.0 / n_j) * (
                        math.sin(2.0 * math.pi * (e_j + 1) / n_j + phi_j)
                        - math.sin(2.0 * math.pi * e_j / n_j + phi_j)
                    )
                    dz = 1.0 / n_j
                    err = math.sqrt((p2[0] - p1[0] - dx) ** 2 + (p2[1] - p1[1] - dy) ** 2 + (p2[2] - p1[2] - dz) ** 2)
                    max_hasse_disp_err = max(max_hasse_disp_err, err)

    apex_witnesses = {}
    for N in [30, 900, 720]:
        ax, ay, az = p97_embed(N, N)
        apex_witnesses[str(N)] = {
            "sorted_primes": sorted(factorize(N).keys()),
            "exponents": [factorize(N)[p] for p in sorted(factorize(N).keys())],
            "apex_xyz": [ax, ay, az],
            "apex_radius": math.hypot(ax, ay),
            "apex_defect_sq": ax**2 + ay**2,
            "moebius": moebius(N),
        }

    ok = (
        max_height_err < 1e-13
        and max_omega_err == 0
        and max_hasse_disp_err < 1e-13
        and apex_witnesses["30"]["apex_radius"] < 1e-14
        and apex_witnesses["900"]["apex_radius"] < 1e-14
        and apex_witnesses["30"]["apex_defect_sq"] < 1e-28
        and apex_witnesses["900"]["apex_defect_sq"] < 1e-28
        and apex_witnesses["30"]["moebius"] == -1
        and apex_witnesses["900"]["moebius"] == 0
        and abs(apex_witnesses["720"]["apex_defect_sq"] - 0.892582) < 1e-5
    )
    return {
        "pass": bool(ok),
        "atoms_checked": atoms,
        "total_divisors_checked": total_divisors_checked,
        "total_covers_checked": total_covers_checked,
        "max_height_err": max_height_err,
        "max_omega_err": max_omega_err,
        "max_hasse_disp_err": max_hasse_disp_err,
        "apex_witnesses": apex_witnesses,
    }


# ---------------------------------------------------------------------------
# Suite 2: II.3c Superclass & Exact-Conductor Harmonic Bridge
# ---------------------------------------------------------------------------
def run_suite_2() -> dict:
    max_phase_loss_err = 0
    phase_loss_samples = {}
    for N in list(range(1, 121)) + [720]:
        divs = divisors(N)
        lhs = sum(totient(q) - 1 for q in divs)
        rhs = N - len(divs)
        max_phase_loss_err = max(max_phase_loss_err, abs(lhs - rhs))
        if N in (12, 30, 60, 120, 720):
            phase_loss_samples[str(N)] = {"tau": len(divs), "phase_loss": lhs, "N_minus_tau": rhs}

    spectral_atoms = [12, 24, 30, 36, 40, 60]
    max_idem_err = 0.0
    max_proj_err = 0.0
    max_ortho_err = 0.0

    for N in spectral_atoms:
        xs = np.arange(N, dtype=np.float64)
        units = [u for u in range(N) if math.gcd(u, N) == 1]
        phi_N = len(units)
        P_N = np.zeros((N, N), dtype=np.complex128)
        for u in units:
            for x in range(N):
                P_N[x, (u * x) % N] += 1.0 / phi_N
        max_idem_err = max(max_idem_err, float(np.max(np.abs(P_N @ P_N - P_N))))

        divs = divisors(N)
        ram_vecs = {}
        for q in divs:
            q_units = [b for b in range(q) if math.gcd(b, q) == 1]
            phi_q = len(q_units)
            modes = [np.exp(2j * math.pi * b * xs / q) for b in q_units]
            c_q = np.sum(modes, axis=0)
            ram_vecs[q] = c_q
            max_proj_err = max(max_proj_err, float(np.max(np.abs(P_N @ c_q - c_q))))
            for mode in modes:
                max_proj_err = max(max_proj_err, float(np.max(np.abs(P_N @ mode - c_q / phi_q))))

        for q1 in divs:
            for q2 in divs:
                ip = np.vdot(ram_vecs[q1], ram_vecs[q2])
                target = float(N * totient(q1)) if q1 == q2 else 0.0
                max_ortho_err = max(max_ortho_err, float(abs(ip - target)))

    ok = (
        max_phase_loss_err == 0
        and max_idem_err < 1e-13
        and max_proj_err < 1e-12
        and max_ortho_err < 1e-10
    )
    return {
        "pass": bool(ok),
        "phase_loss_N_range": "1..120 and 720",
        "max_phase_loss_err": max_phase_loss_err,
        "phase_loss_samples": phase_loss_samples,
        "spectral_atoms": spectral_atoms,
        "max_idem_err": max_idem_err,
        "max_proj_err": max_proj_err,
        "max_ortho_err": max_ortho_err,
    }


# ---------------------------------------------------------------------------
# Suite 3: Composite Farey Denominator & Sol's N=40, q=8, chi_4 Fixture
# ---------------------------------------------------------------------------
def centered_saw(t: Fraction) -> Fraction:
    f = t - math.floor(t)
    return Fraction(0) if f == 0 else f - Fraction(1, 2)


def mertens_table(nmax: int) -> List[int]:
    M = [0] * (nmax + 1)
    acc = 0
    for k in range(1, nmax + 1):
        acc += moebius(k)
        M[k] = acc
    return M


def all_dirichlet_characters(q: int) -> List[Dict[int, complex]]:
    """Construct all phi(q) Dirichlet characters on (Z/qZ)^* via cyclic group table."""
    units = [u for u in range(1, q + 1) if math.gcd(u, q) == 1]
    if q == 1:
        return [{1: 1.0 + 0.0j}]
    # Compute additive character characters on (Z/qZ)^* via Chinese Remainder / generators
    # Decompose q into prime powers and represent (Z/p^k)^* cleanly
    fac = factorize(q)
    comp_chars: List[List[Tuple[int, Dict[int, complex]]]] = []
    for p, k in sorted(fac.items()):
        mod = p**k
        u_mod = [u for u in range(mod) if math.gcd(u, mod) == 1]
        if p == 2:
            if k == 1:
                comp_chars.append([(2, {1: 1.0 + 0j})])
            elif k == 2:
                comp_chars.append([
                    (mod, {1: 1.0 + 0j, 3: 1.0 + 0j}),
                    (mod, {1: 1.0 + 0j, 3: -1.0 + 0j}),
                ])
            else:
                # Generated by -1 (order 2) and 5 (order 2^(k-2))
                ord5 = 2 ** (k - 2)
                dlog = {}
                cur = 1
                for b in range(ord5):
                    dlog[cur] = (0, b)
                    dlog[(mod - cur) % mod] = (1, b)
                    cur = (cur * 5) % mod
                clist = []
                for sgn in (0, 1):
                    for j in range(ord5):
                        ch = {}
                        for u in u_mod:
                            a0, b0 = dlog[u]
                            ch[u] = ((-1) ** (sgn * a0)) * np.exp(2j * math.pi * j * b0 / ord5)
                        clist.append((mod, ch))
                comp_chars.append(clist)
        else:
            # Cyclic group of order phi(mod) = p^(k-1)*(p-1)
            phi_m = totient(mod)
            g = next(
                cand for cand in u_mod
                if len({pow(cand, t, mod) for t in range(phi_m)}) == phi_m
            )
            dlog = {pow(g, t, mod): t for t in range(phi_m)}
            clist = []
            for j in range(phi_m):
                ch = {u: complex(np.exp(2j * math.pi * j * dlog[u] / phi_m)) for u in u_mod}
                clist.append((mod, ch))
            comp_chars.append(clist)

    # Tensor product over prime-power components
    chars = [{u % q: 1.0 + 0j for u in units}]
    for clist in comp_chars:
        mod = next(iter(clist[0][1].keys())) * 0 + clist[0][0]
        new_chars = []
        for base in chars:
            for _, ch in clist:
                prod = {u % q: base[u % q] * ch[u % mod] for u in units}
                new_chars.append(prod)
        chars = new_chars
    assert len(chars) == len(units)
    return chars


def farey_discrepancy_exact(N: int, q: int, a: int, M_tab: List[int]) -> Fraction:
    return -sum(M_tab[N // k] * centered_saw(Fraction(k * a, q)) for k in range(1, N + 1))


def run_suite_3() -> dict:
    N_max = 60
    M_tab = mertens_table(N_max)
    max_parseval_err = 0.0
    max_lift_err = 0.0
    composite_cases = []

    for N in [40, 60]:
        for q in [4, 6, 8, 9, 10, 12, 15]:
            units_q = [u for u in range(1, q + 1) if math.gcd(u, q) == 1]
            phi_q = len(units_q)
            D_vals = {u % q: complex(farey_discrepancy_exact(N, q, u % q, M_tab)) for u in units_q}
            lhs = sum(abs(v) ** 2 for v in D_vals.values()) / phi_q

            chars_q = all_dirichlet_characters(q)
            # Precompute descended characters for each r | q, r > 1
            chars_by_r = {r: all_dirichlet_characters(r) for r in divisors(q) if r > 1}

            rhs = 0.0
            for psi in chars_q:
                c_direct = sum(D_vals[u % q] * np.conj(psi[u % q]) for u in units_q) / phi_q
                rhs += abs(c_direct) ** 2

                # Reconstruct by gcd(k, q) = d, r = q / d > 1
                c_lifted = 0.0 + 0j
                for d in divisors(q):
                    r = q // d
                    if r <= 1:
                        continue
                    units_r = [v for v in range(1, r) if math.gcd(v, r) == 1]
                    # Check if psi descends to some chi mod r: psi(u) == chi(u mod r) for all u in units_q
                    for chi in chars_by_r[r]:
                        if all(abs(psi[u % q] - chi[u % r]) < 1e-11 for u in units_q):
                            B_r = sum(float(centered_saw(Fraction(v, r))) * np.conj(chi[v]) for v in units_r) / len(units_r)
                            H_dr = sum(chi[l % r] * M_tab[N // (d * l)] for l in range(1, N // d + 1) if math.gcd(l, r) == 1)
                            c_lifted += -B_r * H_dr
                            break
                max_lift_err = max(max_lift_err, float(abs(c_direct - c_lifted)))

            p_err = abs(lhs - rhs)
            max_parseval_err = max(max_parseval_err, p_err)
            composite_cases.append({"N": N, "q": q, "lhs": lhs, "rhs": rhs, "parseval_err": p_err})

    # Sol's exact N=40, q=8, chi_4 fixture
    def chi4(u: int) -> int:
        u %= 4
        if u % 2 == 0:
            return 0
        return 1 if u == 1 else -1

    D40 = {a: farey_discrepancy_exact(40, 8, a, M_tab) for a in (1, 3, 5, 7)}
    by_gcd: Dict[str, str] = {}
    sector_vals: Dict[int, Fraction] = {}
    for d in divisors(8):
        r = 8 // d
        if r == 1:
            sector_vals[d] = Fraction(0)
        elif r == 2:
            # chi_4 has conductor 4, does not descend to r=2
            sector_vals[d] = Fraction(0)
        else:
            units_r = [v for v in range(1, r) if math.gcd(v, r) == 1]
            B_r = sum(centered_saw(Fraction(v, r)) * chi4(v) for v in units_r) / len(units_r)
            H_dr = sum(chi4(l) * M_tab[40 // (d * l)] for l in range(1, 40 // d + 1) if math.gcd(l, r) == 1)
            sector_vals[d] = -B_r * H_dr
        by_gcd[str(d)] = str(sector_vals[d])

    grouped = sector_vals[1] + sector_vals[2]
    grouped_sq = grouped**2
    ungrouped_sq = sector_vals[1] ** 2 + sector_vals[2] ** 2
    interference = 2 * sector_vals[1] * sector_vals[2]
    avg_sq_total = sum(v**2 for v in D40.values()) / 4

    # Primitive odd chi_8 mod 8: (1, 1, -1, -1) on (1, 3, 5, 7)
    chi8 = {1: 1, 3: 1, 5: -1, 7: -1}
    c_chi8 = sum(D40[a] * chi8[a] for a in (1, 3, 5, 7)) / 4
    c_chi8_sq = c_chi8**2

    ok = (
        max_parseval_err < 1e-11
        and max_lift_err < 1e-11
        and sector_vals[1] == Fraction(1, 4)
        and sector_vals[2] == Fraction(-1)
        and grouped_sq == Fraction(9, 16)
        and ungrouped_sq == Fraction(17, 16)
        and interference == Fraction(-1, 2)
        and grouped_sq == ungrouped_sq + interference
        and avg_sq_total == Fraction(13, 16)
        and grouped_sq + c_chi8_sq == avg_sq_total
    )
    return {
        "pass": bool(ok),
        "max_parseval_err": max_parseval_err,
        "max_lift_err": max_lift_err,
        "composite_cases_checked": len(composite_cases),
        "sol_N40_q8_chi4_fixture": {
            "D40_exact": {str(a): str(v) for a, v in D40.items()},
            "by_gcd": by_gcd,
            "grouped_coeff": str(grouped),
            "grouped_sq": str(grouped_sq),
            "ungrouped_sq": str(ungrouped_sq),
            "interference_2Re": str(interference),
            "chi8_coeff": str(c_chi8),
            "chi8_sq": str(c_chi8_sq),
            "parseval_avg_sq": str(avg_sq_total),
        },
    }


# ---------------------------------------------------------------------------
# Suite 4: Liu Concrete Rank-2 U(2) First-Arrow Instance (D = 11)
# ---------------------------------------------------------------------------
def run_suite_4() -> dict:
    T_2pi = np.array([[4.0, 2.0], [3.0, 3.0]], dtype=np.float64)
    W_U_sqrt = np.diag([1.0 / math.sqrt(8.0), 1.0 / math.sqrt(12.0)])
    W_U_inv_sqrt = np.diag([math.sqrt(8.0), math.sqrt(12.0)])
    H_sym_from_T = W_U_sqrt @ T_2pi @ W_U_inv_sqrt
    H_sym_exact = np.array([[4.0, math.sqrt(6.0)], [math.sqrt(6.0), 3.0]], dtype=np.complex128)
    sym_err = float(np.max(np.abs(H_sym_from_T - H_sym_exact.real)))

    e1 = np.array([math.sqrt(3.0 / 5.0), math.sqrt(2.0 / 5.0)], dtype=np.complex128)
    e2 = np.array([math.sqrt(2.0 / 5.0), -math.sqrt(3.0 / 5.0)], dtype=np.complex128)
    eigen_err = max(
        float(np.max(np.abs(H_sym_exact @ e1 - 6.0 * e1))),
        float(np.max(np.abs(H_sym_exact @ e2 - 1.0 * e2))),
    )

    U_u2 = np.eye(2, dtype=np.complex128) + (1.0 / 60.0) * H_sym_exact
    T_pert = (1.0 / 30.0) * H_sym_exact + (1.0 / 3600.0) * (H_sym_exact @ H_sym_exact)
    diff_U2_sq = float(np.max(np.abs((U_u2 @ U_u2 - np.eye(2)) - T_pert)))
    op_norm_T = float(np.linalg.norm(T_pert, ord=2))

    rng = np.random.default_rng(20261204)
    test_vecs = [e1, e2, np.array([1.0 + 0j, 0j]), np.array([0j, 1.0 + 0j])]
    for _ in range(50):
        test_vecs.append(rng.normal(size=2) + 1j * rng.normal(size=2))

    max_gram_err = 0.0
    min_coercivity_ratio = float("inf")
    for y in test_vecs:
        lhs = float(np.sum(np.abs(U_u2 @ y) ** 2))
        rhs = float(np.real(np.vdot(y, (np.eye(2) + T_pert) @ y)))
        max_gram_err = max(max_gram_err, abs(lhs - rhs))
        ny2 = float(np.sum(np.abs(y) ** 2))
        if ny2 > 0:
            min_coercivity_ratio = min(min_coercivity_ratio, lhs / ny2)

    ok = (
        sym_err < 1e-14
        and eigen_err < 1e-14
        and diff_U2_sq < 1e-14
        and op_norm_T <= 0.25 + 1e-14
        and abs(op_norm_T - 0.21) < 1e-12
        and max_gram_err < 1e-13
        and min_coercivity_ratio > 0.5
    )
    return {
        "pass": bool(ok),
        "symmetrization_err": sym_err,
        "eigenpair_err": eigen_err,
        "U_sq_minus_I_eq_T_pert_err": diff_U2_sq,
        "op_norm_T_pert": op_norm_T,
        "eta": 0.25,
        "eta_over_1_minus_eta": 1.0 / 3.0,
        "max_gram_err": max_gram_err,
        "min_coercivity_ratio": min_coercivity_ratio,
        "expected_min_ratio_3721_over_3600": 3721.0 / 3600.0,
        "scope_boundary": "Concrete finite-rank D=11 U(2) pairing instance verified; global infinite-dimensional U(m,m)/U(n) first-arrow estimate remains open.",
    }


def main() -> None:
    s1 = run_suite_1()
    s2 = run_suite_2()
    s3 = run_suite_3()
    s4 = run_suite_4()
    all_pass = s1["pass"] and s2["pass"] and s3["pass"] and s4["pass"]
    report = {
        "all_pass": bool(all_pass),
        "suites_passed": sum(int(s["pass"]) for s in (s1, s2, s3, s4)),
        "suites_total": 4,
        "suite_1_divisor_helix": s1,
        "suite_2_superclass_conductor": s2,
        "suite_3_composite_farey": s3,
        "suite_4_liu_concrete_u2": s4,
    }
    out = pathlib.Path(__file__).resolve().parent / "scout_sol_four_deliverables.json"
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_pass": all_pass, "suites_passed": report["suites_passed"], "suites_total": 4}))
    if not all_pass:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
