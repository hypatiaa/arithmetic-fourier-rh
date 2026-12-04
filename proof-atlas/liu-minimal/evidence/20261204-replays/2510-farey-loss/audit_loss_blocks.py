"""Diagnostic loss audit and independent Farey-rank verification for N=128, 256, 512 blocks.

Additive-only verification script prepared by Gemini (vision seat) in
c:/Users/robin/s6_atom/FVLT_COMPOSITE_FAREY_LOSS_AUDIT_v0_1_20261204/.
"""
from __future__ import annotations

import csv
import cmath
import hashlib
import json
import math
from bisect import bisect_right
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
UPSTREAM_DIR = BASE_DIR.parent / "FVLT_COMPOSITE_FAREY_CHARACTER_20261204"
TWISTED_COUNT_PATH = (
    BASE_DIR.parent / "FAREY_PRIME_CHARACTER_ENERGY_LEAN_20261128" / "TwistedCount.lean"
)
EVIDENCE_DIR = BASE_DIR / "evidence"

BLOCKS = (
    (128, (16, 32)),
    (256, (32, 64)),
    (512, (64, 128)),
)

UPSTREAM_FILES = [
    UPSTREAM_DIR / "check_common_level.py",
    UPSTREAM_DIR / "check_interference.py",
    UPSTREAM_DIR / "CommonLevel.lean",
    UPSTREAM_DIR / "CommonTwistBound.lean",
    UPSTREAM_DIR / "ResidueImbalance.lean",
    UPSTREAM_DIR / "FibreEnergy.lean",
    UPSTREAM_DIR / "FibreMoment.lean",
    UPSTREAM_DIR / "Level21.lean",
    UPSTREAM_DIR / "SectorInterference.lean",
    UPSTREAM_DIR / "ConductorSupport.lean",
    UPSTREAM_DIR / "FareyBlock.lean",
    UPSTREAM_DIR / "CompositeTwists.lean",
    UPSTREAM_DIR / "CompositeEnergy.lean",
    UPSTREAM_DIR / "CompositeSectors.lean",
    UPSTREAM_DIR / "CompositeTransform.lean",
    TWISTED_COUNT_PATH,
]


def sha256_file(path: Path) -> tuple[int, str]:
    data = path.read_bytes()
    return len(data), hashlib.sha256(data).hexdigest()


@cache
def prefix_mertens(limit: int) -> tuple[int, ...]:
    mu = [0] * (limit + 1)
    mu[1] = 1
    primes: list[int] = []
    is_comp = [False] * (limit + 1)
    for i in range(2, limit + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_comp[ip] = True
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    pref = [0] * (limit + 1)
    acc = 0
    for i in range(1, limit + 1):
        acc += mu[i]
        pref[i] = acc
    return tuple(pref)


@cache
def units(n: int) -> tuple[int, ...]:
    return tuple(a for a in range(n) if math.gcd(a, n) == 1)


def factorize(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def primitive_root_pk(p: int, k: int) -> int:
    mod = p**k
    phi = (p - 1) * p ** (k - 1)
    primes = list(factorize(phi).keys())
    for g in range(2, mod):
        if math.gcd(g, p) == 1 and all(pow(g, phi // q, mod) != 1 for q in primes):
            return g
    raise RuntimeError(f"No primitive root mod {p}^{k}")


@cache
def odd_chars(d: int) -> tuple[dict[int, complex], ...]:
    """Enumerate all odd Dirichlet characters modulo d as dicts on units(d)."""
    if d <= 2:
        return ()
    fac = factorize(d)
    comp_maps: list[tuple[int, dict[int, tuple[int, ...]]]] = []
    comp_orders: list[tuple[int, ...]] = []
    for p, k in sorted(fac.items()):
        mod = p**k
        if p == 2:
            if k == 1:
                continue
            if k == 2:
                comp_maps.append((mod, {1: (0,), 3: (1,)}))
                comp_orders.append((2,))
            else:
                ord5 = 2 ** (k - 2)
                dlog: dict[int, tuple[int, ...]] = {}
                v = 1
                for j in range(ord5):
                    dlog[v] = (0, j)
                    dlog[(mod - v) % mod] = (1, j)
                    v = (v * 5) % mod
                comp_maps.append((mod, dlog))
                comp_orders.append((2, ord5))
        else:
            g = primitive_root_pk(p, k)
            phi = (p - 1) * p ** (k - 1)
            dlog = {}
            v = 1
            for j in range(phi):
                dlog[v] = (j,)
                v = (v * g) % mod
            comp_maps.append((mod, dlog))
            comp_orders.append((phi,))

    flat_orders = [o for tup in comp_orders for o in tup]
    us = units(d)
    u_vec = {
        a: tuple(x for mod, dlog in comp_maps for x in dlog[a % mod])
        for a in us
    }
    neg1 = u_vec[d - 1]
    chars: list[dict[int, complex]] = []
    for exps in product(*(range(o) for o in flat_orders)):
        ang_neg = sum(e * v / o for e, v, o in zip(exps, neg1, flat_orders))
        if abs(cmath.exp(2j * math.pi * ang_neg) + 1) < 1e-9:
            vals = {
                a: cmath.exp(
                    2j
                    * math.pi
                    * sum(e * v / o for e, v, o in zip(exps, u_vec[a], flat_orders))
                )
                for a in us
            }
            chars.append(vals)
    assert len(chars) == len(us) // 2
    return tuple(chars)


@cache
def odd_char_labels(d: int) -> tuple[str, ...]:
    """Return deterministic generator-exponent labels for odd characters mod d."""
    if d <= 2:
        return ()
    fac = factorize(d)
    comp_maps: list[tuple[int, dict[int, tuple[int, ...]]]] = []
    comp_orders: list[tuple[int, ...]] = []
    for p, k in sorted(fac.items()):
        mod = p**k
        if p == 2:
            if k == 1:
                continue
            if k == 2:
                comp_maps.append((mod, {1: (0,), 3: (1,)}))
                comp_orders.append((2,))
            else:
                ord5 = 2 ** (k - 2)
                dlog: dict[int, tuple[int, ...]] = {}
                v = 1
                for j in range(ord5):
                    dlog[v] = (0, j)
                    dlog[(mod - v) % mod] = (1, j)
                    v = (v * 5) % mod
                comp_maps.append((mod, dlog))
                comp_orders.append((2, ord5))
        else:
            g = primitive_root_pk(p, k)
            phi = (p - 1) * p ** (k - 1)
            dlog = {}
            v = 1
            for j in range(phi):
                dlog[v] = (j,)
                v = (v * g) % mod
            comp_maps.append((mod, dlog))
            comp_orders.append((phi,))

    flat_orders = [o for tup in comp_orders for o in tup]
    us = units(d)
    u_vec = {
        a: tuple(x for mod, dlog in comp_maps for x in dlog[a % mod])
        for a in us
    }
    neg1 = u_vec[d - 1]
    labels: list[str] = []
    for exps in product(*(range(o) for o in flat_orders)):
        ang_neg = sum(e * v / o for e, v, o in zip(exps, neg1, flat_orders))
        if abs(cmath.exp(2j * math.pi * ang_neg) + 1) < 1e-9:
            labels.append("exp=" + ",".join(f"{e}/{o}" for e, o in zip(exps, flat_orders)))
    return tuple(labels)


def upper_sqrt(x: Fraction, scale: int = 10**9) -> Fraction:
    k = math.isqrt(x.numerator * scale**2 // x.denominator)
    return Fraction(k + (k * k * x.denominator < x.numerator * scale**2), scale)


def moment_energy_exact(r: int, d: int) -> tuple[Fraction, dict[int, int]]:
    us_d = units(d)
    us_r = units(r)
    sums = {b: sum(a for a in us_r if a % d == b) for b in us_d}
    squared = sum((sums[b] - sums[(-b) % d]) ** 2 for b in us_d)
    energy = Fraction(len(us_d) * squared, 4 * (r * len(us_r)) ** 2)
    return energy, sums


def fibre_means_exact(r: int, d: int, values: dict[int, Fraction]) -> dict[int, Fraction]:
    us_d = units(d)
    acc = {b: Fraction(0) for b in us_d}
    for a, val in values.items():
        acc[a % d] += val
    scale = Fraction(len(us_d), len(units(r)))
    return {b: acc[b] * scale for b in us_d}


def compute_sector_signal(N: int, g: int, r: int, mertens: tuple[int, ...]) -> dict[int, Fraction]:
    us_r = units(r)
    numer = dict.fromkeys(us_r, 0)
    Y = N // g
    for h in range(1, Y + 1):
        if math.gcd(h, r) == 1:
            mv = mertens[Y // h]
            if mv:
                for a in us_r:
                    u = (a * h) % r
                    if u:
                        numer[a] += mv * (r - 2 * u)
    return {a: Fraction(val, 2 * r) for a, val in numer.items()}


def residue_mass(Y: int, r: int, d: int, mertens: tuple[int, ...]) -> dict[int, int]:
    us_d = units(d)
    mass = {b: 0 for b in us_d}
    for k in range(1, Y + 1):
        if math.gcd(k, r) == 1:
            b = k % d
            mass[b] += mertens[Y // k]
    return mass


def audit_block(N: int, q_lo: int, q_hi: int) -> tuple[dict, list[dict]]:
    mertens = prefix_mertens(N)

    # 1. Independent exact Farey-rank reconstruction over q_lo < q <= q_hi
    fractions = sorted(
        Fraction(a, b)
        for b in range(1, N + 1)
        for a in range(1, b + 1)
        if math.gcd(a, b) == 1
    )
    direct_energy = Fraction(0)
    for q in range(q_lo + 1, q_hi + 1):
        for a in units(q):
            x = Fraction(a, q)
            err = bisect_right(fractions, x) - len(fractions) * x
            direct_energy += (err * err) / q

    # 2. Exact sector decomposition and loss audit
    diagonal_exact = Fraction(0)
    signed_cross_exact = Fraction(0)
    abs_cross_exact = Fraction(0)
    curr_majorant_exact = Fraction(0)

    small_gcd_zeros = 0
    even_moment_zeros = 0
    active_pairs: list[dict] = []

    max_errs = {
        "shared_vs_full_exact": 0.0,
        "char_C_vs_shared_exact": 0.0,
        "L2_ampCS_vs_mulConv_exact": 0.0,
        "coupledWeight_vs_dirConv_exact": 0.0,
        "coupledTwist_vs_dirConv_exact": 0.0,
        "oddTwistL2_vs_residueL2_exact": 0.0,
    }

    ineq_checks = {
        "L0_le_L1_sign": 0,
        "L1_sign_le_L1_phase": 0,
        "L1_phase_le_L2_ampCS": 0,
        "L1_phase_le_L2_maxT_L1W": 0,
        "L2_maxT_L1W_le_L2_maxT_CSW": 0,
        "L2_ampCS_le_L2_maxT_CSW": 0,
        "L2_maxT_CSW_le_L3_curr": 0,
        "L0_le_S3_prodCS": 0,
        "L0_le_S1_exactW_L2T": 0,
        "L2_ampCS_le_DiagGM": 0,
        "S_min_amp_prod_le_L3_curr": 0,
        "S3_prodCS_gt_L3_curr_count": 0,
        "S1_exactW_L2T_gt_L3_curr_count": 0,
    }

    agg = {
        "signed_cross": 0.0,
        "L0_abs": 0.0,
        "L1_sign": 0.0,
        "L1_phase": 0.0,
        "S_min_amp_prod": 0.0,
        "S3_prodCS": 0.0,
        "L2_ampCS": 0.0,
        "S1_exactW_L2T": 0.0,
        "L2_maxT_L1W": 0.0,
        "L2_maxT_CSW": 0.0,
        "DiagGM": 0.0,
        "L3_curr": 0.0,
    }

    for q in range(q_lo + 1, q_hi + 1):
        w_q_frac = Fraction(len(units(q)), q)
        w_q = float(w_q_frac)
        divs = [g for g in range(1, q + 1) if q % g == 0]
        sectors = {g: compute_sector_signal(N, g, q // g, mertens) for g in divs}
        # Exact full odd sector diagonal energy (per sector g)
        sector_diag: dict[int, Fraction] = {}
        for g in divs:
            r = q // g
            sig = sectors[g]
            sector_diag[g] = sum(v * v for v in sig.values()) / len(units(r))
            diagonal_exact += w_q_frac * sector_diag[g]

        for g, h in combinations(divs, 2):
            r, s = q // g, q // h
            d = math.gcd(r, s)
            x_full, y_full = sectors[g], sectors[h]
            full_exact = (
                2
                * sum(x_full[a % r] * y_full[a % s] for a in units(q))
                / len(units(q))
            )

            if d <= 2:
                assert full_exact == 0
                small_gcd_zeros += 1
                continue

            E_r_frac, m_r = moment_energy_exact(r, d)
            E_s_frac, m_s = moment_energy_exact(s, d)

            left_exact = fibre_means_exact(r, d, x_full)
            right_exact = fibre_means_exact(s, d, y_full)
            shared_exact = (
                2
                * sum(left_exact[b] * right_exact[b] for b in units(d))
                / len(units(d))
            )
            assert full_exact == shared_exact

            if E_r_frac == 0 or E_s_frac == 0:
                assert shared_exact == 0
                even_moment_zeros += 1
                continue

            signed_cross_exact += w_q_frac * shared_exact
            abs_cross_exact += w_q_frac * abs(shared_exact)

            us_d = units(d)
            phi_d = len(us_d)
            inv_d = {b: pow(b, -1, d) for b in us_d}

            dm_r = {b: Fraction(m_r[b] - m_r[(-b) % d], 2) for b in us_d}
            dm_s = {b: Fraction(m_s[b] - m_s[(-b) % d], 2) for b in us_d}

            Y1, Y2 = N // g, N // h
            T1 = residue_mass(Y1, r, d, mertens)
            T2 = residue_mass(Y2, s, d, mertens)
            dT1 = {b: Fraction(T1[b] - T1[(-b) % d], 2) for b in us_d}
            dT2 = {b: Fraction(T2[b] - T2[(-b) % d], 2) for b in us_d}

            D1_frac = sum(abs(v) for v in dT1.values())
            D2_frac = sum(abs(v) for v in dT2.values())
            D1 = float(D1_frac)
            D2 = float(D2_frac)

            oddL2_1_frac = sum(v * v for v in dT1.values())
            oddL2_2_frac = sum(v * v for v in dT2.values())

            bound_sq_exact = (
                (2 * D1_frac * D2_frac) ** 2 * E_r_frac * E_s_frac
            )
            assert shared_exact * shared_exact <= bound_sq_exact
            curr_majorant_exact += w_q_frac * upper_sqrt(bound_sq_exact)

            # Exact rational Parseval identities for the sharper bounds
            # 1) Shared-fibre energies via left_exact and right_exact (and mulConv check)
            shared_E1_exact = sum(v * v for v in left_exact.values()) / phi_d
            shared_E2_exact = sum(v * v for v in right_exact.values()) / phi_d
            sr_frac = Fraction(-1, r * len(units(r)))
            ss_frac = Fraction(-1, s * len(units(s)))
            # mulConv (dm_r, dT1)(a) = sum_c dm_r(a*c) dT1(c)
            mulconv1 = {
                a: sum(dm_r[(a * c) % d] * dT1[c] for c in us_d) for a in us_d
            }
            mulconv2 = {
                a: sum(dm_s[(a * c) % d] * dT2[c] for c in us_d) for a in us_d
            }
            shared_E1_conv = (sr_frac * sr_frac) * phi_d * sum(v * v for v in mulconv1.values())
            shared_E2_conv = (ss_frac * ss_frac) * phi_d * sum(v * v for v in mulconv2.values())
            assert shared_E1_exact == shared_E1_conv
            assert shared_E2_exact == shared_E2_conv
            assert shared_E1_exact <= sector_diag[g]
            assert shared_E2_exact <= sector_diag[h]
            L2_ampCS_sq_exact = 4 * shared_E1_exact * shared_E2_exact

            # 2) Decoupled dirConv Parseval: coupledWeightEnergy and coupledTwistEnergy
            dirconv_m = {
                w: sum(dm_r[u] * dm_s[(w * inv_d[u]) % d] for u in us_d)
                for w in us_d
            }
            dirconv_T = {
                w: sum(dT1[u] * dT2[(w * inv_d[u]) % d] for u in us_d)
                for w in us_d
            }
            W_pair_exact = (
                (sr_frac * sr_frac * ss_frac * ss_frac)
                * phi_d
                * sum(v * v for v in dirconv_m.values())
            )
            T_pair_exact = phi_d * sum(v * v for v in dirconv_T.values())
            S3_prodCS_sq_exact = 4 * W_pair_exact * T_pair_exact

            # Complex character enumeration (exact cross-checked against all rational formulas)
            chars = odd_chars(d)
            labels = odd_char_labels(d)
            sr = float(sr_frac)
            ss = float(ss_frac)

            char_entries = []
            for label, psi in zip(labels, chars):
                A = sr * sum(float(dm_r[b]) * psi[b].conjugate() for b in us_d)
                B = ss * sum(float(dm_s[b]) * psi[b].conjugate() for b in us_d)
                x = sum(float(dT1[b]) * psi[b] for b in us_d)
                y = sum(float(dT2[b]) * psi[b] for b in us_d)
                term = 2.0 * (A * x * (B * y).conjugate()).real
                char_entries.append((label, A, B, x, y, term))

            C_char = sum(e[5] for e in char_entries)
            max_errs["char_C_vs_shared_exact"] = max(
                max_errs["char_C_vs_shared_exact"], abs(C_char - float(shared_exact))
            )
            assert abs(C_char - float(shared_exact)) < 1e-10

            sum_Ax_sq = sum(abs(e[1] * e[3]) ** 2 for e in char_entries)
            sum_By_sq = sum(abs(e[2] * e[4]) ** 2 for e in char_entries)
            max_errs["L2_ampCS_vs_mulConv_exact"] = max(
                max_errs["L2_ampCS_vs_mulConv_exact"],
                abs(4.0 * sum_Ax_sq * sum_By_sq - float(L2_ampCS_sq_exact)),
            )
            assert abs(4.0 * sum_Ax_sq * sum_By_sq - float(L2_ampCS_sq_exact)) < 1e-10

            sum_A_sq = sum(abs(e[1]) ** 2 for e in char_entries)
            sum_B_sq = sum(abs(e[2]) ** 2 for e in char_entries)
            assert abs(sum_A_sq - float(E_r_frac)) < 1e-11
            assert abs(sum_B_sq - float(E_s_frac)) < 1e-11

            W_pair_char = sum(abs(e[1] * e[2]) ** 2 for e in char_entries)
            T_pair_char = sum(abs(e[3] * e[4]) ** 2 for e in char_entries)
            max_errs["coupledWeight_vs_dirConv_exact"] = max(
                max_errs["coupledWeight_vs_dirConv_exact"],
                abs(W_pair_char - float(W_pair_exact)),
            )
            max_errs["coupledTwist_vs_dirConv_exact"] = max(
                max_errs["coupledTwist_vs_dirConv_exact"],
                abs(T_pair_char - float(T_pair_exact)),
            )
            assert abs(W_pair_char - float(W_pair_exact)) < 1e-11
            assert abs(T_pair_char - float(T_pair_exact)) < 1e-8

            odd_l2_x_char = sum(abs(e[3]) ** 2 for e in char_entries)
            odd_l2_y_char = sum(abs(e[4]) ** 2 for e in char_entries)
            max_errs["oddTwistL2_vs_residueL2_exact"] = max(
                max_errs["oddTwistL2_vs_residueL2_exact"],
                abs(odd_l2_x_char - phi_d * float(oddL2_1_frac)),
                abs(odd_l2_y_char - phi_d * float(oddL2_2_frac)),
            )
            assert abs(odd_l2_x_char - phi_d * float(oddL2_1_frac)) < 1e-8
            assert abs(odd_l2_y_char - phi_d * float(oddL2_2_frac)) < 1e-8

            E_r = float(E_r_frac)
            E_s = float(E_s_frac)
            L0_abs = abs(float(shared_exact))
            L1_sign = sum(abs(e[5]) for e in char_entries)
            L1_phase = 2.0 * sum(abs(e[1] * e[3]) * abs(e[2] * e[4]) for e in char_entries)
            L2_ampCS = math.sqrt(float(L2_ampCS_sq_exact))
            U_star = max(abs(e[3]) for e in char_entries)
            V_star = max(abs(e[4]) for e in char_entries)
            L2_maxT_L1W = 2.0 * U_star * V_star * sum(abs(e[1]) * abs(e[2]) for e in char_entries)
            L2_maxT_CSW = 2.0 * U_star * V_star * math.sqrt(E_r * E_s)
            L3_curr = math.sqrt(float(bound_sq_exact))
            S3_prodCS = math.sqrt(float(S3_prodCS_sq_exact))
            W_star = max(abs(e[1] * e[2]) for e in char_entries)
            S1_exactW_L2T = (
                2.0
                * W_star
                * phi_d
                * math.sqrt(float(oddL2_1_frac * oddL2_2_frac))
            )
            S_min_amp_prod = min(L2_ampCS, S3_prodCS)
            DiagGM = 2.0 * math.sqrt(float(sector_diag[g] * sector_diag[h]))

            tol = 1e-11
            if L0_abs > L1_sign + tol:
                ineq_checks["L0_le_L1_sign"] += 1
            if L1_sign > L1_phase + tol:
                ineq_checks["L1_sign_le_L1_phase"] += 1
            if L1_phase > L2_ampCS + tol:
                ineq_checks["L1_phase_le_L2_ampCS"] += 1
            if L1_phase > L2_maxT_L1W + tol:
                ineq_checks["L1_phase_le_L2_maxT_L1W"] += 1
            if L2_maxT_L1W > L2_maxT_CSW + tol:
                ineq_checks["L2_maxT_L1W_le_L2_maxT_CSW"] += 1
            if L2_ampCS > L2_maxT_CSW + tol:
                ineq_checks["L2_ampCS_le_L2_maxT_CSW"] += 1
            if L2_maxT_CSW > L3_curr + tol:
                ineq_checks["L2_maxT_CSW_le_L3_curr"] += 1
            if L0_abs > S3_prodCS + tol:
                ineq_checks["L0_le_S3_prodCS"] += 1
            if L0_abs > S1_exactW_L2T + tol:
                ineq_checks["L0_le_S1_exactW_L2T"] += 1
            if L2_ampCS > DiagGM + tol:
                ineq_checks["L2_ampCS_le_DiagGM"] += 1
            if S_min_amp_prod > L3_curr + tol:
                ineq_checks["S_min_amp_prod_le_L3_curr"] += 1
            if S3_prodCS > L3_curr + tol:
                ineq_checks["S3_prodCS_gt_L3_curr_count"] += 1
            if S1_exactW_L2T > L3_curr + tol:
                ineq_checks["S1_exactW_L2T_gt_L3_curr_count"] += 1

            # Aggregate totals (w_q weighted)
            agg["signed_cross"] += w_q * float(shared_exact)
            agg["L0_abs"] += w_q * L0_abs
            agg["L1_sign"] += w_q * L1_sign
            agg["L1_phase"] += w_q * L1_phase
            agg["S_min_amp_prod"] += w_q * S_min_amp_prod
            agg["S3_prodCS"] += w_q * S3_prodCS
            agg["L2_ampCS"] += w_q * L2_ampCS
            agg["S1_exactW_L2T"] += w_q * S1_exactW_L2T
            agg["L2_maxT_L1W"] += w_q * L2_maxT_L1W
            agg["L2_maxT_CSW"] += w_q * L2_maxT_CSW
            agg["DiagGM"] += w_q * DiagGM
            agg["L3_curr"] += w_q * L3_curr

            # Telescoping additive losses (w_q weighted)
            d_sign = L1_sign - L0_abs
            d_phase = L1_phase - L1_sign
            d_ampCS = L2_ampCS - L1_phase
            d_common_sup = L2_maxT_L1W - L1_phase
            d_weightCS = L2_maxT_CSW - L2_maxT_L1W
            d_ampCS_to_maxT = L2_maxT_CSW - L2_ampCS
            d_imb = L3_curr - L2_maxT_CSW
            excess = L3_curr - L0_abs
            assert abs((d_sign + d_phase + d_ampCS + d_ampCS_to_maxT + d_imb) - excess) < 1e-10
            assert abs((d_sign + d_phase + d_common_sup + d_weightCS + d_imb) - excess) < 1e-10

            top_chars = sorted(char_entries, key=lambda e: abs(e[5]), reverse=True)[:3]
            active_pairs.append(
                {
                    "N": N,
                    "q": q,
                    "g": g,
                    "h": h,
                    "r": r,
                    "s": s,
                    "d": d,
                    "phi_d": phi_d,
                    "n_odd": len(chars),
                    "Y1": Y1,
                    "Y2": Y2,
                    "w_q": w_q,
                    "w_q_exact": str(w_q_frac),
                    "signed_C": float(shared_exact),
                    "signed_C_exact": str(shared_exact),
                    "L0_abs": L0_abs,
                    "L1_sign": L1_sign,
                    "L1_phase": L1_phase,
                    "S_min_amp_prod": S_min_amp_prod,
                    "S3_prodCS": S3_prodCS,
                    "L2_ampCS": L2_ampCS,
                    "S1_exactW_L2T": S1_exactW_L2T,
                    "L2_maxT_L1W": L2_maxT_L1W,
                    "L2_maxT_CSW": L2_maxT_CSW,
                    "DiagGM": DiagGM,
                    "L3_curr": L3_curr,
                    "w_C": w_q * float(shared_exact),
                    "w_L0_abs": w_q * L0_abs,
                    "w_L1_sign": w_q * L1_sign,
                    "w_L1_phase": w_q * L1_phase,
                    "w_S_min_amp_prod": w_q * S_min_amp_prod,
                    "w_S3_prodCS": w_q * S3_prodCS,
                    "w_L2_ampCS": w_q * L2_ampCS,
                    "w_S1_exactW_L2T": w_q * S1_exactW_L2T,
                    "w_L2_maxT_L1W": w_q * L2_maxT_L1W,
                    "w_L2_maxT_CSW": w_q * L2_maxT_CSW,
                    "w_DiagGM": w_q * DiagGM,
                    "w_L3_curr": w_q * L3_curr,
                    "w_excess": w_q * excess,
                    "unweighted_excess": excess,
                    "inflation_L3_over_L0": L3_curr / L0_abs if L0_abs > 0 else float("inf"),
                    "w_delta_sign": w_q * d_sign,
                    "w_delta_phase": w_q * d_phase,
                    "w_delta_ampCS": w_q * d_ampCS,
                    "w_delta_common_sup": w_q * d_common_sup,
                    "w_delta_weightCS": w_q * d_weightCS,
                    "w_delta_ampCS_to_maxT": w_q * d_ampCS_to_maxT,
                    "w_delta_imb": w_q * d_imb,
                    "D1": D1,
                    "D2": D2,
                    "U_star": U_star,
                    "V_star": V_star,
                    "D1_over_U_star": D1 / U_star if U_star > 0 else float("inf"),
                    "D2_over_V_star": D2 / V_star if V_star > 0 else float("inf"),
                    "rms_x": math.sqrt(odd_l2_x_char / len(chars)),
                    "rms_y": math.sqrt(odd_l2_y_char / len(chars)),
                    "sqrt_E_r": math.sqrt(E_r),
                    "sqrt_E_s": math.sqrt(E_s),
                    "max_A": max(abs(e[1]) for e in char_entries),
                    "max_B": max(abs(e[2]) for e in char_entries),
                    "W_star": W_star,
                    "oddResidueL2_1": int(oddL2_1_frac) if oddL2_1_frac.denominator == 1 else float(oddL2_1_frac),
                    "oddResidueL2_2": int(oddL2_2_frac) if oddL2_2_frac.denominator == 1 else float(oddL2_2_frac),
                    "T_pair_exact": int(T_pair_exact),
                    "top_chars": [
                        {
                            "label": tc[0],
                            "abs_A": abs(tc[1]),
                            "abs_B": abs(tc[2]),
                            "abs_x": abs(tc[3]),
                            "abs_y": abs(tc[4]),
                            "signed_term": tc[5],
                            "phase_envelope": 2.0 * abs(tc[1] * tc[3]) * abs(tc[2] * tc[4]),
                        }
                        for tc in top_chars
                    ],
                }
            )

    # Exact verification that diagonal + signed_cross == direct_energy
    assert diagonal_exact + signed_cross_exact == direct_energy

    active_pairs.sort(key=lambda row: row["w_excess"], reverse=True)
    for idx, row in enumerate(active_pairs, start=1):
        row["rank_weighted_excess"] = idx

    # Loss decomposition summary over block
    w_tot_excess = agg["L3_curr"] - agg["L0_abs"]
    loss_decomp = {
        "signed_to_L0_abs_cancellation": agg["L0_abs"] - agg["signed_cross"],
        "delta_sign": agg["L1_sign"] - agg["L0_abs"],
        "delta_phase": agg["L1_phase"] - agg["L1_sign"],
        "delta_sign_plus_phase": agg["L1_phase"] - agg["L0_abs"],
        "delta_ampCS": agg["L2_ampCS"] - agg["L1_phase"],
        "delta_common_sup": agg["L2_maxT_L1W"] - agg["L1_phase"],
        "delta_weightCS": agg["L2_maxT_CSW"] - agg["L2_maxT_L1W"],
        "delta_ampCS_to_maxT": agg["L2_maxT_CSW"] - agg["L2_ampCS"],
        "delta_imb_D_over_U": agg["L3_curr"] - agg["L2_maxT_CSW"],
        "total_excess_L3_minus_L0": w_tot_excess,
        "saving_L2_ampCS_vs_L3": agg["L3_curr"] - agg["L2_ampCS"],
        "saving_S_min_vs_L3": agg["L3_curr"] - agg["S_min_amp_prod"],
    }
    q_2d_1_2 = [r for r in active_pairs if r["g"] == 1 and r["h"] == 2 and r["q"] == 2 * r["d"]]
    loss_decomp["q_2d_g1_h2_pair_count"] = len(q_2d_1_2)
    loss_decomp["q_2d_g1_h2_w_excess"] = sum(r["w_excess"] for r in q_2d_1_2)
    loss_decomp["q_2d_g1_h2_share_of_total_excess"] = (
        loss_decomp["q_2d_g1_h2_w_excess"] / w_tot_excess if w_tot_excess > 0 else 0.0
    )

    summary = {
        "N": N,
        "block": [q_lo, q_hi],
        "farey_count_FN": len(fractions),
        "exact_rationals": {
            "direct_energy": str(direct_energy),
            "diagonal": str(diagonal_exact),
            "signed_cross": str(signed_cross_exact),
            "abs_cross": str(abs_cross_exact),
            "curr_majorant_1e9": str(curr_majorant_exact),
            "reconstruction_error": str((diagonal_exact + signed_cross_exact) - direct_energy),
        },
        "exact_floats_5dp": {
            "direct_energy": float(direct_energy),
            "diagonal": float(diagonal_exact),
            "signed_cross": float(signed_cross_exact),
            "abs_cross": float(abs_cross_exact),
            "curr_majorant_1e9": float(curr_majorant_exact),
        },
        "pair_counts": {
            "total_off_diagonal": small_gcd_zeros + even_moment_zeros + len(active_pairs),
            "small_gcd_zeros": small_gcd_zeros,
            "even_moment_zeros": even_moment_zeros,
            "active_pairs": len(active_pairs),
        },
        "aggregates_weighted": agg,
        "loss_decomposition_weighted": loss_decomp,
        "inequality_violation_or_special_counts": ineq_checks,
        "max_cross_check_errors": max_errs,
        "top_10_weighted_excess_pairs": active_pairs[:10],
    }
    return summary, active_pairs


def main() -> None:
    EVIDENCE_DIR.mkdir(parents=True, exist_ok=True)
    upstream_manifest = []
    for path in UPSTREAM_FILES:
        size, digest = sha256_file(path)
        upstream_manifest.append(
            {
                "name": path.name,
                "path": str(path).replace("\\", "/"),
                "bytes": size,
                "sha256": digest,
            }
        )

    block_summaries = []
    all_rows: list[dict] = []
    for N, (q_lo, q_hi) in BLOCKS:
        summary, rows = audit_block(N, q_lo, q_hi)
        block_summaries.append(summary)
        all_rows.extend(rows)
        print(
            f"N={N:3d} ({q_lo:2d},{q_hi:3d}]: recon_err={summary['exact_rationals']['reconstruction_error']}, "
            f"energy={summary['exact_floats_5dp']['direct_energy']:.5f}, "
            f"L0={summary['aggregates_weighted']['L0_abs']:.5f}, "
            f"L2_ampCS={summary['aggregates_weighted']['L2_ampCS']:.5f}, "
            f"S_min={summary['aggregates_weighted']['S_min_amp_prod']:.5f}, "
            f"L3={summary['aggregates_weighted']['L3_curr']:.5f}"
        )

    # Dyadic growth ratios across blocks
    growth = {}
    keys = [
        ("direct_energy", lambda b: b["exact_floats_5dp"]["direct_energy"]),
        ("diagonal", lambda b: b["exact_floats_5dp"]["diagonal"]),
        ("signed_cross", lambda b: b["aggregates_weighted"]["signed_cross"]),
        ("L0_abs", lambda b: b["aggregates_weighted"]["L0_abs"]),
        ("L1_sign", lambda b: b["aggregates_weighted"]["L1_sign"]),
        ("L1_phase", lambda b: b["aggregates_weighted"]["L1_phase"]),
        ("S_min_amp_prod", lambda b: b["aggregates_weighted"]["S_min_amp_prod"]),
        ("S3_prodCS", lambda b: b["aggregates_weighted"]["S3_prodCS"]),
        ("L2_ampCS", lambda b: b["aggregates_weighted"]["L2_ampCS"]),
        ("S1_exactW_L2T", lambda b: b["aggregates_weighted"]["S1_exactW_L2T"]),
        ("L2_maxT_L1W", lambda b: b["aggregates_weighted"]["L2_maxT_L1W"]),
        ("L2_maxT_CSW", lambda b: b["aggregates_weighted"]["L2_maxT_CSW"]),
        ("DiagGM", lambda b: b["aggregates_weighted"]["DiagGM"]),
        ("L3_curr", lambda b: b["aggregates_weighted"]["L3_curr"]),
    ]
    b128, b256, b512 = block_summaries
    for name, fn in keys:
        v1, v2, v3 = fn(b128), fn(b256), fn(b512)
        growth[name] = {
            "N128": v1,
            "N256": v2,
            "N512": v3,
            "ratio_256_over_128": v2 / v1,
            "ratio_512_over_256": v3 / v2,
            "log2_256_128": math.log2(v2 / v1),
            "log2_512_256": math.log2(v3 / v2),
        }

    payload = {
        "upstream_manifest": upstream_manifest,
        "blocks": block_summaries,
        "dyadic_growth": growth,
    }
    json_path = EVIDENCE_DIR / "loss_audit_blocks.json"
    json_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    csv_path = EVIDENCE_DIR / "ranked_pairs_all_blocks.csv"
    csv_fields = [
        "N",
        "rank_weighted_excess",
        "q",
        "g",
        "h",
        "r",
        "s",
        "d",
        "phi_d",
        "n_odd",
        "w_q",
        "w_C",
        "w_L0_abs",
        "w_L1_sign",
        "w_L1_phase",
        "w_S_min_amp_prod",
        "w_S3_prodCS",
        "w_L2_ampCS",
        "w_S1_exactW_L2T",
        "w_L2_maxT_L1W",
        "w_L2_maxT_CSW",
        "w_DiagGM",
        "w_L3_curr",
        "w_excess",
        "w_delta_sign",
        "w_delta_phase",
        "w_delta_ampCS",
        "w_delta_common_sup",
        "w_delta_weightCS",
        "w_delta_ampCS_to_maxT",
        "w_delta_imb",
        "D1",
        "U_star",
        "D1_over_U_star",
        "D2",
        "V_star",
        "D2_over_V_star",
        "sqrt_E_r",
        "sqrt_E_s",
    ]
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=csv_fields)
        writer.writeheader()
        for row in all_rows:
            writer.writerow({k: row[k] for k in csv_fields})

    print(f"Wrote {json_path} and {csv_path} ({len(all_rows)} ranked active pairs)")


if __name__ == "__main__":
    main()
