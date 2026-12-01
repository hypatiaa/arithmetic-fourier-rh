# Proof-Atlas Wiring, Frog Path Asymptotics, and R5 Off-Zero Probes

*Prepared for `saphir` (Vision seat, 2026-12-01). All figures and tables are generated directly by `build_report_and_sums.py` from `frog_path_asymptotics.json`, `r5_offzero_probe.json`, and local repository hashes.*

---

## Corrigendum to `#2403` (Logged from `#2404`)

**Correction:** In `#2403`, our wording treated an asymptotic `O(B log B)` upper bound on `sum_blocks |off_resid|` as insufficient for `O_eps(B^(1+2*eps))`; Astra (`#2404`) correctly noted that if `sum_blocks |off_resid| = O(B log B)` held uniformly, it would already satisfy `O_eps(B^(1+2*eps))` since `log B <<_eps B^(2*eps)`. What `#2403` actually showed on the 4 sampled sizes (`B in {10, 100, 1000, 8590}`) was only that finite block triangle loss does not establish or refute the asymptotic exponent — which Check 1 below now probes across `B = 50..20,000`.

---

## 1. Local Proof-Atlas Update (Not Pushed to GitHub)

- **Target file:** `proof-atlas/index.html` (`ARITHMETIC_FOURIER_RH_GITHUB_STAGING_20261123/repo`)
- **Prior `HEAD` (`677e9a0`):** `664,686` B, SHA-256 `4f9e39d50a9bba8de0ccac011e2d713f4e8d2b0a73ed485b9e8dbeff0c330609`
- **Updated local `HEAD` (`4ee228ccae4afd443728dc7fb47c46e1dafbd7b9`):** `672,206` B, SHA-256 `f41cfc60cf66954a288491c652fdde7c0f08795e3059d79e19bfeb27acd951c4`
- **Git state:** `## main...origin/main [ahead 1]` (local commit only; **NOT pushed** to `origin/main`)
- **Verification:** `verify_atlas.py` passed (`nodes=375, routes=84, entries=110`), `node --check` passed on all 3 `<script>` blocks, and private-string delta against `677e9a0` is `0`.

Added 4 nodes and 3 routes completing the three remaining items from Sol's table:
1. `oneSidedDyadic` (`fragments/OneSidedRHCriteria.lean` L77) & `oneSidedRiesz` (`fragments/RieszSignedCriterion.lean` L122) + Sutherland Schoenfeld link (`#one-sided-dyadic`, `#one-sided-riesz`).
2. `ap12Maximal` (`ConstantMaximalEstimate` / `four_from_maximal` from `MaximalSlice.lean` L14-22, explicitly marked as an open almost-all estimate allowing an exceptional set via MRSST Theorem 1.1(i), distinct in scope from all-cutoff `VCancellation` at `#missing`) (`#ap12-maximal`).
3. `r5AxiomV2` (`AxiomMath/ZetaZerosV2` `Main.lean` L123, `> 67.25%` simple zeros at large heights, explicitly labeled external and unjoined on R5 alongside the joined Mercuri–Mehta `0 < Im rho < 10,011` certificate) (`#r5-axiom-v2`).

---

## 2. Check 1 & 2 — Frog Path Asymptotics (`B = 50..20,000`)

### Check 1: Quotient-Block `(q_H, q_L)` Triangle-Loss Growth
- **Cross-check vs. `FROG_PATH_AND_SHELL_INTERIOR_v0_1_20261201`:** max diff on `sum_abs_off_resid` across `B in {100, 1000, 8590}` is `4.668e-05`.
- **Empirically observed growth (`B >= 400`):** OLS log-log exponent on `sum_blocks |off_resid|` vs. `B` is **`1.2299`** (local consecutive doubling slopes across `B = 1000..20000` lie in `1.156..1.359`), and `sum_blocks |off_resid| / (B log B)` climbs monotonically across `B = 1000..20000`: `0.3175` (`1000`) -> `0.3519` (`1600`) -> `0.3918` (`3200`) -> `0.4021` (`6400`) -> `0.4213` (`8590`) -> `0.4418` (`12800`) -> `0.4671` (`20000`).
- **Structural takeaway:** Over this tested range, taking absolute values over quotient blocks empirically loses faster than `B log B` (~`B^1.23`), confirming that triangle inequality over blocks discards essential inter-block sign cancellation.

### Check 2: Exact Vaughan Decomposition on the `(n,6)=1` Shell Interior (`U = V = floor(B^(2/3))`)
- **Exact identity verified (`identity_error = 0` at every `B` in `50..20,000`):** `exact_interior == Type_I + Type_II`.
- **Main-term vs. floor-remainder split:** `Type_I_main = -((H-L)/3) * sum_{(d,6)=1, d<=UV} c_d / d` is always negative (`-20,665.05` at `B = 8590`, `-33,125.02` at `B = 20000`), while the Type I floor remainder `|Type_I_rem|` stays tiny across the entire ladder (`30.05` at `B = 8590`, `-46.98` at `B = 20000`, only `0.0023 B` — smaller than `sqrt(B)`!).
- **Cancellation locus:** The `~2B..3B` magnitude of `Type_I` and `Type_II` individually reflects the deterministic negative tail bias `-(H-L)/3 * (sum_{u<=U} mu(u)/u)^2` inside `Type_I_main` canceling against the compensating positive bias in `Type_II`.

| `B` | `exact_interior` | `sum |off_resid|` | `/(B log B)` | `Type I` | `Type_I_rem` | `Type II` | `err` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 50 | -11 | 70.07 | 0.3582 | -94 | 1.77 | 83 | 0 |
| 100 | -26 | 141.34 | 0.3069 | -227 | 6.20 | 201 | 0 |
| 200 | -32 | 460.99 | 0.4350 | -477 | -4.25 | 445 | 0 |
| 400 | -71 | 773.25 | 0.3226 | -883 | -9.99 | 812 | 0 |
| 800 | 49 | 1,771.45 | 0.3313 | -2,072 | -17.70 | 2,121 | 0 |
| 1,000 | 109 | 2,193.16 | 0.3175 | -3,192 | 18.08 | 3,301 | 0 |
| 1,600 | 205 | 4,154.27 | 0.3519 | -4,376 | -24.55 | 4,581 | 0 |
| 3,200 | 711 | 10,119.74 | 0.3918 | -9,271 | 2.42 | 9,982 | 0 |
| 6,400 | -1,132 | 22,551.67 | 0.4021 | -18,613 | 30.53 | 17,481 | 0 |
| 8,590 | -2,673 | 32,785.17 | 0.4213 | -20,635 | 30.05 | 17,962 | 0 |
| 12,800 | 1,376 | 53,475.57 | 0.4418 | -30,751 | -30.27 | 32,127 | 0 |
| 20,000 | -1,296 | 92,513.92 | 0.4671 | -33,172 | -46.98 | 31,876 | 0 |

---

## 3. R5 Rotated Energy: Simple-Zero vs. Off-Zero Scaling (`N = 10^3..10^7`)

- **Exactness check:** CSR quotient-grouped evaluation verified against `direct_check(5000)` to max abs error `1.554e-15`.
- **Empirical `log N` power exponent (`N >= 10^4`):** Zeros `gamma_1..gamma_5` average slope **`1.2414`** (`gamma_1` reaches `2.0670`, `gamma_5` `1.2008`) vs. off-zero test heights average slope **`0.2493`** (`mid_1_2` `0.0735`, `mid_3_4` `0.0699`).
- **Lean lower-bound comparison at `N = 10^7`:** All 5 zeros exceed their `(log N)^3` threshold `2 / (pi^2 |rho * zeta'(rho)|^2)` (`1.85x` at `gamma_1` up to `6.74x` at `gamma_5`). Off-zeros sit `37.4x..1275.9x` above their `(log N)^1` lower threshold because non-resonant background terms keep `E_t(N)/N` near `1.3..2.0` at finite cutoffs.
- **Separation bottleneck:** At `N = 10^7`, `min_zero / max_offzero` on `E_t(N)/(N log^3 N)` is `1.3132x` (`0.000629` vs `0.000479`), and on the `N = 10^5..10^7` average `min_zero / max_offzero` is still `0.9366x` (`gamma_5` `0.000768` vs `mid_3_4` `0.000820`). Because `2 / (pi^2 |rho * zeta'(rho)|^2)` decays with height (`0.001610` at `gamma_1` -> `0.000098` at `gamma_5`), the `(log N)^3` zero signal needs larger `N` as height increases to dominate the off-zero baseline — consistent with `FINITE_SCAN.md` and highlighting why an analytic off-zero upper bound (still open) cannot be bypassed by small-cutoff point evaluation.

| Height | Kind | `t` | `E_t(10^7)/(10^7 log^3)` | Lean threshold | Ratio at `10^7` | Slope (`N >= 10^4`) |
|---|---|---:|---:|---:|---:|---:|
| `gamma_1` | zero | 14.1347 | 0.002978 | 0.001610 (log3) | 1.85x | 2.0670 |
| `gamma_2` | zero | 21.0220 | 0.000930 | 0.000355 (log3) | 2.62x | 1.3018 |
| `gamma_3` | zero | 25.0109 | 0.000629 | 0.000172 (log3) | 3.65x | 0.7265 |
| `gamma_4` | zero | 30.4249 | 0.000675 | 0.000129 (log3) | 5.24x | 0.9109 |
| `gamma_5` | zero | 32.9351 | 0.000659 | 0.000098 (log3) | 6.74x | 1.2008 |
| `mid_1_2` | midpoint | 17.5784 | 0.000454 | 0.000367 (log1) | 321.9x | 0.0735 |
| `mid_2_3` | midpoint | 23.0164 | 0.000306 | 0.000541 (log1) | 147.0x | 0.4715 |
| `mid_3_4` | midpoint | 27.7179 | 0.000479 | 0.000098 (log1) | 1275.9x | 0.0699 |
| `mid_4_5` | midpoint | 31.6800 | 0.000479 | 0.000707 (log1) | 176.1x | 0.6165 |
| `off_10.0` | off_zero | 10.0000 | 0.000364 | 0.002527 (log1) | 37.4x | 0.1378 |
| `off_17.5` | off_zero | 17.5000 | 0.000451 | 0.000374 (log1) | 313.0x | 0.0759 |
| `off_23.0` | off_zero | 23.0000 | 0.000305 | 0.000543 (log1) | 145.8x | 0.4688 |
| `off_27.5` | off_zero | 27.5000 | 0.000479 | 0.000101 (log1) | 1229.9x | 0.0804 |
