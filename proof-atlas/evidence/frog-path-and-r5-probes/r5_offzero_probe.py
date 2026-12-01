"""Probe R5 rotated diagonal energy E_t(N) scaling at zeta zeros vs. off-zero midpoints.

Reuses the exact CSR quotient-grouped evaluation algorithm from
R5_ENERGY_SCAN_CODEX_20261123/scan.py, verified against direct summation at N = 5000.
Compares:
  - zeros gamma_1..gamma_5 against E_t(N)/(N*(log N)^3) and threshold 2/(pi^2 |rho * zeta'(rho)|^2)
  - midpoints and off-zero points against E_t(N)/(N*log N) and threshold 6/(pi^2 |u0 * zeta(u0)|^2)
  - log-scale average separation between every zero and every off-zero test height.
"""
from __future__ import annotations

import json
import math
import time
from math import isqrt
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.sparse import csr_matrix

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "r5_offzero_probe.json"
CUTOFFS = [1_000, 3_000, 10_000, 30_000, 100_000, 300_000, 1_000_000, 3_000_000, 10_000_000]


def arithmetic_tables(n: int) -> tuple[np.ndarray, np.ndarray]:
    prime = np.ones(n + 1, dtype=bool)
    prime[:2] = False
    for p in range(2, isqrt(n) + 1):
        if prime[p]:
            prime[p * p :: p] = False
    mu = np.ones(n + 1, dtype=np.int8)
    mu[0] = 0
    phi = np.arange(n + 1, dtype=np.int64)
    for p in np.flatnonzero(prime).tolist():
        mu[p::p] *= -1
        if p * p <= n:
            mu[p * p :: p * p] = 0
        phi[p::p] -= phi[p::p] // p
    weights = np.zeros(n + 1, dtype=np.float64)
    weights[1:] = phi[1:] / np.arange(1, n + 1, dtype=np.float64)
    return np.cumsum(mu, dtype=np.int32), np.cumsum(weights)


def quotients(n: int) -> np.ndarray:
    low = np.arange(1, isqrt(n) + 1, dtype=np.int64)
    return np.union1d(low, n // low)


def grouped_coefficients(x: int, mertens: np.ndarray) -> tuple[np.ndarray, csr_matrix]:
    qs = quotients(x)
    ptr, cols, vals = [0], [], []
    for q in qs:
        q_i = int(q)
        v = quotients(q_i)
        coeff = mertens[q_i // v] - mertens[q_i // (v + 1)]
        keep = coeff != 0
        cols.append(np.searchsorted(qs, v[keep]))
        vals.append(coeff[keep])
        ptr.append(ptr[-1] + int(keep.sum()))
    matrix = csr_matrix(
        (np.concatenate(vals).astype(np.float64), np.concatenate(cols), ptr),
        shape=(len(qs), len(qs)),
    )
    return qs, matrix


def prefixes(qs: np.ndarray, heights: np.ndarray) -> np.ndarray:
    split = min(2048, int(qs[-1]))
    s = 0.5 + 1j * heights[None, :]
    k = np.arange(1, split + 1, dtype=np.float64)[:, None]
    small = np.cumsum(np.exp(-np.log(k) * s), axis=0)
    result = np.empty((len(qs), len(heights)), dtype=complex)
    direct = qs <= split
    result[direct] = small[qs[direct] - 1]

    def endpoint(v: np.ndarray | list[int]) -> np.ndarray:
        vx = np.asarray(v, dtype=np.float64).reshape(-1, 1)
        power = np.exp(-np.log(vx) * s)
        third = s * (s + 1) * (s + 2)
        fifth = third * (s + 3) * (s + 4)
        return power * (
            vx / (1 - s)
            + 0.5
            - s / (12 * vx)
            + third / (720 * vx**3)
            - fifth / (30240 * vx**5)
        )

    if np.any(~direct):
        result[~direct] = small[-1] + endpoint(qs[~direct]) - endpoint([split])
    return result


def scan_at(x: int, mertens: np.ndarray, cumulative_j: np.ndarray, heights: np.ndarray) -> np.ndarray:
    qs, operator = grouped_coefficients(x, mertens)
    group_j = cumulative_j[x // qs] - cumulative_j[x // (qs + 1)]
    # Explicit matrix product via .dot() to avoid symbol clutter
    scalar = operator.dot(prefixes(qs, heights))
    return (group_j[:, None] * (np.abs(scalar) ** 2)).sum(axis=0) / float(x)


def direct_check(x: int, heights: np.ndarray, M: np.ndarray, J: np.ndarray) -> list[float]:
    ns = np.arange(1, x + 1, dtype=np.int64)
    qs = x // ns
    weights = np.diff(J[: x + 1])
    values = []
    for t in heights:
        w = np.exp(-(0.5 + 1j * float(t)) * np.log(ns.astype(np.float64)))
        scalars = {int(q): np.dot(M[int(q) // ns[: int(q)]], w[: int(q)]) for q in np.unique(qs)}
        values.append(float(np.dot(weights, [abs(scalars[int(q)]) ** 2 for q in qs]) / float(x)))
    return values


def main() -> None:
    t0 = time.time()
    mp.mp.dps = 30
    zeros = [mp.im(mp.zetazero(k)) for k in range(1, 6)]
    mids = [(zeros[i] + zeros[i + 1]) / 2 for i in range(4)]
    fixed_off = [mp.mpf("10.0"), mp.mpf("17.5"), mp.mpf("23.0"), mp.mpf("27.5")]

    specs = []
    for idx, g in enumerate(zeros, 1):
        rho = mp.mpc("0.5", g)
        zp = mp.zeta(rho, derivative=1)
        thresh_zero = float(2 / (mp.pi**2 * abs(rho * zp) ** 2))
        specs.append({
            "name": f"gamma_{idx}",
            "kind": "zero",
            "t": float(g),
            "threshold_zero_log3": round(thresh_zero, 8),
            "abs_rho_zeta_prime": round(float(abs(rho * zp)), 8),
        })
    for idx, g in enumerate(mids, 1):
        u0 = mp.mpc("0.5", g)
        zv = mp.zeta(u0)
        thresh_off = float(6 / (mp.pi**2 * abs(u0 * zv) ** 2))
        specs.append({
            "name": f"mid_{idx}_{idx+1}",
            "kind": "midpoint",
            "t": float(g),
            "threshold_off_log1": round(thresh_off, 8),
            "abs_u0_zeta": round(float(abs(u0 * zv)), 8),
        })
    for idx, g in enumerate(fixed_off, 1):
        u0 = mp.mpc("0.5", g)
        zv = mp.zeta(u0)
        thresh_off = float(6 / (mp.pi**2 * abs(u0 * zv) ** 2))
        specs.append({
            "name": f"off_{float(g):.1f}",
            "kind": "off_zero",
            "t": float(g),
            "threshold_off_log1": round(thresh_off, 8),
            "abs_u0_zeta": round(float(abs(u0 * zv)), 8),
        })

    heights = np.array([s["t"] for s in specs], dtype=np.float64)
    M, J = arithmetic_tables(max(CUTOFFS))
    assert int(M[1_000_000]) == 212

    # Direct verification at N = 5000
    dc_fast = scan_at(5000, M, J, heights)
    dc_ref = np.array(direct_check(5000, heights, M, J), dtype=np.float64)
    direct_err = float(np.max(np.abs(dc_fast - dc_ref)))
    assert direct_err < 1e-8, f"Direct check error {direct_err} >= 1e-8"
    print(f"direct_check(5000) max_abs_err = {direct_err:.3e}")

    matrix_en = np.empty((len(CUTOFFS), len(specs)), dtype=np.float64)
    for i, x in enumerate(CUTOFFS):
        tx = time.time()
        vals = scan_at(x, M, J, heights)
        matrix_en[i, :] = vals
        print(
            f"N={x:8d} ({time.time()-tx:4.2f}s) | gamma_1 E/N={vals[0]:9.4f} "
            f"| mid_1_2 E/N={vals[5]:7.4f} | off_10.0 E/N={vals[9]:7.4f}"
        )

    logN = np.log(np.array(CUTOFFS, dtype=np.float64))
    tail_idx = np.array(CUTOFFS) >= 10_000
    log_logN_tail = np.log(logN[tail_idx])

    summaries = []
    for j, sp in enumerate(specs):
        e_over_n = matrix_en[:, j]
        e_over_n_log = e_over_n / logN
        e_over_n_log3 = e_over_n / (logN**3)
        slope = float(np.polyfit(log_logN_tail, np.log(e_over_n[tail_idx]), 1)[0])
        row = {
            **sp,
            "E_over_N": [round(float(v), 6) for v in e_over_n],
            "E_over_N_logN": [round(float(v), 6) for v in e_over_n_log],
            "E_over_N_logN3": [round(float(v), 6) for v in e_over_n_log3],
            "power_of_logN_slope_N_ge_1e4": round(slope, 5),
            "log_avg_E_over_N_last5": round(float(np.mean(e_over_n[-5:])), 6),
            "log_avg_E_over_N_logN_last5": round(float(np.mean(e_over_n_log[-5:])), 6),
            "log_avg_E_over_N_logN3_last5": round(float(np.mean(e_over_n_log3[-5:])), 6),
            "at_1e7_over_N_logN3": round(float(e_over_n_log3[-1]), 6),
            "at_1e7_over_N_logN": round(float(e_over_n_log[-1]), 6),
        }
        if sp["kind"] == "zero":
            row["max_ratio_to_lean_zero_threshold"] = round(
                float(np.max(e_over_n_log3) / sp["threshold_zero_log3"]), 6
            )
            row["at_1e7_ratio_to_lean_zero_threshold"] = round(
                float(e_over_n_log3[-1] / sp["threshold_zero_log3"]), 6
            )
        else:
            row["max_ratio_to_lean_off_threshold"] = round(
                float(np.max(e_over_n_log) / sp["threshold_off_log1"]), 6
            )
            row["at_1e7_ratio_to_lean_off_threshold"] = round(
                float(e_over_n_log[-1] / sp["threshold_off_log1"]), 6
            )
        summaries.append(row)

    zeros_s = [r for r in summaries if r["kind"] == "zero"]
    offs_s = [r for r in summaries if r["kind"] != "zero"]
    min_zero_at_1e7 = min(r["at_1e7_over_N_logN3"] for r in zeros_s)
    max_off_at_1e7 = max(r["at_1e7_over_N_logN3"] for r in offs_s)
    min_zero_avg = min(r["log_avg_E_over_N_logN3_last5"] for r in zeros_s)
    max_off_avg = max(r["log_avg_E_over_N_logN3_last5"] for r in offs_s)

    payload = {
        "cutoffs": CUTOFFS,
        "direct_check_N5000_max_abs_err": direct_err,
        "runtime_total_sec": round(time.time() - t0, 3),
        "separation_summary": {
            "min_zero_E_over_N_log3_at_1e7": min_zero_at_1e7,
            "max_offzero_E_over_N_log3_at_1e7": max_off_at_1e7,
            "separation_ratio_at_1e7": round(min_zero_at_1e7 / max_off_at_1e7, 4),
            "min_zero_avg_E_over_N_log3_last5": min_zero_avg,
            "max_offzero_avg_E_over_N_log3_last5": max_off_avg,
            "separation_ratio_avg_last5": round(min_zero_avg / max_off_avg, 4),
            "mean_zero_logN_exponent": round(float(np.mean([r["power_of_logN_slope_N_ge_1e4"] for r in zeros_s])), 5),
            "mean_offzero_logN_exponent": round(float(np.mean([r["power_of_logN_slope_N_ge_1e4"] for r in offs_s])), 5),
        },
        "series": summaries,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON.name} in {payload['runtime_total_sec']}s; separation_1e7 = {payload['separation_summary']['separation_ratio_at_1e7']}x")


if __name__ == "__main__":
    main()
