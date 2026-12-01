"""Frog Path asymptotic probes on the (n, 6) = 1 common square-shell interior (L(B), B^2].

Check 1: Quotient-block (q_H, q_L) triangle-loss scaling across B in
         {50, 100, 200, 400, 800, 1000, 1600, 3200, 6400, 8590, 12800},
         cross-checked against core_pairs.py and prior B=100, 1000, 8590 evidence.

Check 2: Exact Vaughan identity on (L(B), B^2] restricted to (n, 6) = 1 with
         U = V = floor(B^(2/3)), splitting interior = Type I + Type II (0 integer error),
         and Type I = smooth main term + floor-remainder error.
"""
from __future__ import annotations

import json
import math
import time
from collections import defaultdict
from fractions import Fraction
from math import isqrt
from pathlib import Path

import numpy as np

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "frog_path_asymptotics.json"
LADDER = [50, 100, 200, 400, 800, 1000, 1600, 3200, 6400, 8590, 12800, 20000]


def build_mobius(limit: int) -> np.ndarray:
    is_p = np.ones(limit + 1, dtype=bool)
    is_p[:2] = False
    for p in range(2, isqrt(limit) + 1):
        if is_p[p]:
            is_p[p * p :: p] = False
    primes = np.flatnonzero(is_p)
    mu = np.ones(limit + 1, dtype=np.int8)
    mu[0] = 0
    for p0 in primes:
        p = int(p0)
        mu[p::p] *= -1
        p2 = p * p
        if p2 <= limit:
            mu[p2::p2] = 0
    return mu


def coprime6_count(n: np.ndarray | int) -> np.ndarray | int:
    return 2 * (n // 6) + (n % 6 >= 1) + (n % 6 >= 5)


def active_divisors(b: int, mu: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    idx = np.arange(1, b + 1, dtype=np.int64)
    mask = (idx % 2 != 0) & (idx % 3 != 0) & (mu[1 : b + 1] != 0)
    return idx[mask], mu[1 : b + 1][mask].astype(np.int64)


def run_quotient_blocks(b: int, mu: np.ndarray) -> dict:
    t0 = time.time()
    high = b * b
    low = ((b + 1) ** 2 - 1) // 2
    dm_frac = Fraction(high - low, 3)
    dm = float(dm_frac)
    divs, sgns = active_divisors(b, mu)
    m = len(divs)
    stride_q = b + 2

    # Exact core_pairs totals first (integer arithmetic for interior/diagonal + Fraction for smooth)
    interior = diagonal = 0
    for i in range(m):
        d = int(divs[i])
        w = int(sgns[i])
        prods = d * divs
        cnts = coprime6_count(high // prods) - coprime6_count(low // prods)
        interior -= w * int(np.dot(sgns, cnts))
        diagonal -= int(cnts[i])

    # Accumulate (q_H, q_L) off-diagonal blocks vectorized in row batches
    blocks_off: dict[tuple[int, int], list[float]] = defaultdict(lambda: [0.0, 0.0, 0.0])
    batch_size = 200
    for i0 in range(0, m, batch_size):
        i1 = min(m, i0 + batch_size)
        d_sub = divs[i0:i1, None]
        s_sub = sgns[i0:i1, None]
        t_mat = d_sub * divs[None, :]
        sgn_mat = s_sub * sgns[None, :]
        diag_mask = np.zeros_like(t_mat, dtype=bool)
        for rr in range(i1 - i0):
            diag_mask[rr, i0 + rr] = True

        small_mask = t_mat <= b
        if np.any(small_mask):
            t_sm = t_mat[small_mask]
            sg_sm = sgn_mat[small_mask]
            dg_sm = diag_mask[small_mask]
            for tv, sv, isd in zip(t_sm, sg_sm, dg_sm):
                if isd:
                    continue
                tv_i, sv_i = int(tv), int(sv)
                qh, ql = high // tv_i, low // tv_i
                cnt = coprime6_count(qh) - coprime6_count(ql)
                rec = blocks_off[(qh, ql)]
                rec[0] += 1.0
                rec[1] += -sv_i * cnt
                rec[2] += -sv_i * (dm / tv_i)

        big_mask = (~small_mask) & (~diag_mask)
        if np.any(big_mask):
            t_bg = t_mat[big_mask]
            sg_bg = sgn_mat[big_mask]
            qh = high // t_bg
            ql = low // t_bg
            cnt = coprime6_count(qh) - coprime6_count(ql)
            keys = qh * stride_q + ql
            uniq, inv = np.unique(keys, return_inverse=True)

            ex_arr = (-sg_bg * cnt).astype(np.float64)
            dn_arr = (-sg_bg * (dm / t_bg)).astype(np.float64)

            c_off = np.bincount(inv, minlength=len(uniq))
            e_off = np.bincount(inv, weights=ex_arr, minlength=len(uniq))
            d_off = np.bincount(inv, weights=dn_arr, minlength=len(uniq))
            for idx_k, kv in enumerate(uniq):
                kv_i = int(kv)
                qh_i, ql_i = divmod(kv_i, stride_q)
                rec = blocks_off[(qh_i, ql_i)]
                rec[0] += float(c_off[idx_k])
                rec[1] += float(e_off[idx_k])
                rec[2] += float(d_off[idx_k])

    sum_abs_off_resid = sum(abs(v[1] - v[2]) for v in blocks_off.values())
    sum_off_resid = sum(v[1] - v[2] for v in blocks_off.values())
    harmonic = sum(Fraction(int(w), int(d)) for d, w in zip(divs, sgns))
    off_smooth_float = -float(dm_frac) * float(harmonic * harmonic) + float(dm_frac) * sum(
        1.0 / (int(d) * int(d)) for d in divs
    )
    direct_off_resid = (interior - diagonal) - off_smooth_float
    assert abs(sum_off_resid - direct_off_resid) < 1e-6, (
        f"Off-resid sum mismatch at B={b}: {sum_off_resid} vs {direct_off_resid}"
    )

    dt = time.time() - t0
    return {
        "B": b,
        "H": high,
        "L": low,
        "num_blocks": len(blocks_off),
        "exact_interior": int(interior),
        "diagonal_total": int(diagonal),
        "sum_off_resid": float(sum_off_resid),
        "abs_sum_off_resid": float(abs(sum_off_resid)),
        "sum_abs_off_resid": float(sum_abs_off_resid),
        "ratio_to_B": float(sum_abs_off_resid / b),
        "ratio_to_B_logB": float(sum_abs_off_resid / (b * math.log(b))),
        "corner_1_0_abs_resid": float(abs(blocks_off[(1, 0)][1] - blocks_off[(1, 0)][2])) if (1, 0) in blocks_off else 0.0,
        "runtime_sec": round(dt, 3),
    }


def run_vaughan_split(b: int, mu: np.ndarray, expected_interior: int) -> dict:
    """Exact Vaughan identity on (L(B), B^2] restricted to (n, 6) = 1."""
    t0 = time.time()
    high = b * b
    low = ((b + 1) ** 2 - 1) // 2
    u = int(b ** (2.0 / 3.0))
    v = u
    assert low > max(u, v), f"Need L={low} > max(U,V)={max(u,v)}"

    uv = u * v
    max_b_type2 = high // (u + 1)
    assert len(mu) > max(uv, max_b_type2)

    # Active M_U weights on (d, 6)=1, 1 <= d <= U
    u_divs, u_mu = active_divisors(u, mu)
    v_divs, v_mu = active_divisors(v, mu)

    # Type I: c_d = sum_{a*b=d, a<=U, b<=V} mu(a)*mu(b) for d <= UV, (d,6)=1
    c_arr = np.zeros(uv + 1, dtype=np.int64)
    # Vectorized convolution over u_divs
    for a, wa in zip(u_divs, u_mu):
        prods = int(a) * v_divs
        c_arr[prods] += int(wa) * v_mu

    d_nz = np.flatnonzero(c_arr)
    c_nz = c_arr[d_nz]
    cnt_i = coprime6_count(high // d_nz) - coprime6_count(low // d_nz)
    type_i = int(-np.dot(c_nz, cnt_i))

    # Type I main term (smooth approximation) vs floor remainder
    dm = (high - low) / 3.0
    type_i_main = float(-dm * np.sum(c_nz.astype(np.float64) / d_nz.astype(np.float64)))
    type_i_rem = float(type_i - type_i_main)

    # Type II: sum_{b > V, (b,6)=1, b <= H/(U+1)} beta(b) * sum_{max(U, L//b) < a <= H//b, (a,6)=1} mu(a)
    # where beta(b) = - sum_{d | b, d <= V} mu(d)
    beta = np.zeros(max_b_type2 + 1, dtype=np.int64)
    for d, wd in zip(v_divs, v_mu):
        beta[int(d) :: int(d)] -= int(wd)
    # Zero out b <= V and (b,6) != 1 (for safety; though L//b < a requires (b,6)=1 anyway)
    beta[: v + 1] = 0
    idx_all = np.arange(max_b_type2 + 1, dtype=np.int64)
    cop6 = (idx_all % 2 != 0) & (idx_all % 3 != 0)
    beta[~cop6] = 0

    # Prefix sum A_U(x) = sum_{U < a <= x, (a,6)=1} mu(a)
    mu_cop6 = np.zeros(max_b_type2 + 1, dtype=np.int64)
    mu_cop6[u + 1 :] = mu[u + 1 : max_b_type2 + 1] * cop6[u + 1 :]
    pref_a = np.cumsum(mu_cop6)

    b_nz = np.flatnonzero(beta)
    beta_nz = beta[b_nz]
    hi_a = high // b_nz
    lo_a = np.maximum(u, low // b_nz)
    # Only keep where lo_a < hi_a
    keep = lo_a < hi_a
    b_nz = b_nz[keep]
    beta_nz = beta_nz[keep]
    hi_a = hi_a[keep]
    lo_a = lo_a[keep]

    a_sums = pref_a[hi_a] - pref_a[lo_a]
    type_ii = int(np.dot(beta_nz, a_sums))

    assert type_i + type_ii == expected_interior, (
        f"Vaughan identity mismatch at B={b}: {type_i} + {type_ii} = {type_i + type_ii} != {expected_interior}"
    )

    dt = time.time() - t0
    return {
        "B": b,
        "U": u,
        "V": v,
        "UV": uv,
        "max_b_type2": int(max_b_type2),
        "exact_interior": int(expected_interior),
        "type_I": int(type_i),
        "type_II": int(type_ii),
        "identity_error": int((type_i + type_ii) - expected_interior),
        "type_I_main": round(type_i_main, 6),
        "type_I_rem": round(type_i_rem, 6),
        "abs_type_I_over_B": round(abs(type_i) / b, 6),
        "abs_type_II_over_B": round(abs(type_ii) / b, 6),
        "abs_type_I_rem_over_B": round(abs(type_i_rem) / b, 6),
        "type_I_coeffs_nonzero": int(len(d_nz)),
        "runtime_sec": round(dt, 3),
    }


def main() -> None:
    t_start = time.time()
    max_b = max(LADDER)
    max_u = int(max_b ** (2.0 / 3.0))
    mu_limit = max(max_b, max_u * max_u, (max_b * max_b) // (max_u + 1)) + 10
    mu = build_mobius(mu_limit)

    qb_rows = []
    vaughan_rows = []
    for b in LADDER:
        qb = run_quotient_blocks(b, mu)
        vg = run_vaughan_split(b, mu, qb["exact_interior"])
        qb_rows.append(qb)
        vaughan_rows.append(vg)
        print(
            f"B={b:5d} | int={qb['exact_interior']:6d} | sum|resid|={qb['sum_abs_off_resid']:10.2f} "
            f"(/(B log B)={qb['ratio_to_B_logB']:.4f}) | TypeI={vg['type_I']:7d} TypeII={vg['type_II']:7d} err=0"
        )

    # Cross-check against known core_pairs values at B = 100, 1000, 8590
    by_b = {r["B"]: r for r in qb_rows}
    assert by_b[100]["exact_interior"] == -26
    assert by_b[1000]["exact_interior"] == 109
    assert by_b[8590]["exact_interior"] == -2673

    # Also cross-check sum_abs_off_resid at B=100, 1000, 8590 against prior evidence if present
    prior_ev = Path(__file__).resolve().parent.parent / "FROG_PATH_AND_SHELL_INTERIOR_v0_1_20261201" / "frog_path_evidence.json"
    prior_crosscheck = {}
    if prior_ev.exists():
        pev = json.loads(prior_ev.read_text(encoding="utf-8"))
        for b_str in ("100", "1000", "8590"):
            b_i = int(b_str)
            old_val = pev["module2_quotient_blocks"][b_str]["sum_abs_off_residual"]
            new_val = by_b[b_i]["sum_abs_off_resid"]
            diff = abs(old_val - new_val)
            assert diff < 1e-4, f"Cross-check diff at B={b_i}: {diff}"
            prior_crosscheck[b_str] = {"prior": old_val, "new": new_val, "abs_diff": diff}

    # Compute consecutive log-log slopes for sum_abs_off_resid and sum_abs_off_resid/(B*log B)
    exponents = []
    for k in range(len(qb_rows) - 1):
        r1, r2 = qb_rows[k], qb_rows[k + 1]
        alpha = math.log(r2["sum_abs_off_resid"] / r1["sum_abs_off_resid"]) / math.log(r2["B"] / r1["B"])
        exponents.append({
            "B1": r1["B"],
            "B2": r2["B"],
            "alpha_sum_abs": round(alpha, 6),
        })

    # Overall log-log OLS slope on B >= 400
    tail = [r for r in qb_rows if r["B"] >= 400]
    xs = np.log([r["B"] for r in tail])
    ys = np.log([r["sum_abs_off_resid"] for r in tail])
    slope_tail = float(np.polyfit(xs, ys, 1)[0])

    # OLS slope of sum_abs_off_resid / B on log(B) for B >= 400 (testing c * log(B) + d)
    rat_b = np.array([r["ratio_to_B"] for r in tail])
    lin_c, lin_d = np.polyfit(xs, rat_b, 1)

    payload = {
        "ladder": LADDER,
        "mu_sieve_limit": mu_limit,
        "runtime_total_sec": round(time.time() - t_start, 3),
        "prior_crosscheck": prior_crosscheck,
        "quotient_blocks": qb_rows,
        "quotient_local_exponents": exponents,
        "quotient_tail_fit_B_ge_400": {
            "loglog_exponent": round(slope_tail, 6),
            "ratio_to_B_vs_logB_slope": round(float(lin_c), 6),
            "ratio_to_B_vs_logB_intercept": round(float(lin_d), 6),
        },
        "vaughan_split": vaughan_rows,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON.name} in {payload['runtime_total_sec']}s; log-log tail exponent = {slope_tail:.5f}")


if __name__ == "__main__":
    main()
