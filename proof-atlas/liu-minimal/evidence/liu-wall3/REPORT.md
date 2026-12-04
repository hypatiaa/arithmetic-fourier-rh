# Liu (arXiv:2611.38136v1) Tier B Wall 3 Report: Infinite Hilbert Doubling Series & RT1 Automorphic Mechanism

- **Prepared for:** `saphir` (Vision seat)
- **Run ID:** `wall3_doubling_rt1_audit` (`2026-12-04T01:56:18.464679+00:00`)
- **Pinned predecessor manifest:** `RH_LIU_FINITE_DOUBLING_SEESAW_v0_1_20261203/SHA256SUMS.txt` (`SHA-256 46e8b434fb10db76380a0763e8a3b0a19d5989b33d401a85bbcd8dcde81a0be6`, `9` entries)
- **Evidence inputs:** `evidence/wall3_audit_results.json` (`10025` B, `SHA-256 410096d1c00e1f0251502c4ae1b1c864f75d17c22993aa0ab813a15ced0d67ca`) and `REPLAY_28MOD.txt` (`1808` B, `SHA-256 c36798a9433f9658af26f9c5e9812c076f490af87f40294e3d05c843257784fa`)
- **Honest Standing Boundary:** Zero `sorry`, zero RH/GRH assumptions, zero Wolfram calls. Formalized theorems prove structural Hilbert-space operator inequalities, adjoint return equivariance, exact polynomial identities, and rational ramification-normalized inequalities; remaining concrete automorphic bridges remain open and are listed verbatim below.

## 1. 28-Module Lean 4.35.0 Kernel Replay (`nucleus`)

- **Module:** `LiuWall3DoublingRT1.lean` (`SHA-256 be0b081c6c237830cd3cdf75687cbe390097b6a3487e9e589cacb98f71b4e004`)
- **Replay modules passing:** `28/28` (`Kernel replay PASS LiuWall3DoublingRT1`)
- **Standard-axiom checks (`6/6` theorems):**
  - `'LiuWall3.geometric_word_series_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'LiuWall3.geometric_tail_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'LiuWall3.hilbert_doubling_lower_bound_and_injective' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'LiuWall3.adjoint_return_commutes_of_equivariance' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'LiuWall3.cyclotomic_h_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'LiuWall3.selmer_normalized_length_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]`

## 2. W3-1: Prop 34.1 Infinite Hilbert Doubling Series (`§34.2.2–34.2.3`)

- **Standing:** `exact_rational_and_spectral_probe`

| $\eta$ | $\eta/(1-\eta)$ | $< 1/2$ | Tail $K=1$ | Tail $K=4$ | Tail $K=16$ | $K=60$ partial sum err |
|---|---|---|---|---|---|---|
| `1/4` | `1/3` | `True` | `1/3` | `1/192` | `1/3221225472` | `0.000e+00` |
| `1/5` | `1/4` | `True` | `1/4` | `1/500` | `1/122070312500` | `0.000e+00` |
| `1/10` | `1/9` | `True` | `1/9` | `1/9000` | `1/9000000000000000` | `1.388e-17` |
| `1/100` | `1/99` | `True` | `1/99` | `1/99000000` | `1/99000000000000000000000000000000` | `0.000e+00` |

- **32-D Hilbert probe (`eta=1/4`):** `||K - I||_op = 0.3333333333333333`, `1 - ||K - I|| = 0.6666666666666667`, observed min `Re<y, Ky>/||y||^2 = 0.9313336113585167` (`>= 1/2` across all 50 trials: `True`).

## 3. W3-2: RT1 Fourier Inversion & Euler Norm Relation (`§38.1`)

- **Standing:** `exact_group_algebra_and_dft`

| Group | Order | Dividing primes $\ell \mid \#\mathcal{C}_Q$ | Orthogonality max err | Roundtrip max err |
|---|---|---|---|---|
| `C_12` | `12` | `[2, 3]` | `1.096e-15` | `7.105e-15` |
| `C_6xC_2` | `12` | `[2, 3]` | `8.831e-16` | `3.553e-15` |
| `C_30` | `30` | `[2, 3, 5]` | `3.209e-15` | `3.877e-14` |
| `C_60` | `60` | `[2, 3, 5]` | `5.878e-15` | `1.128e-13` |

| $z$ | $E_p$ | $\varepsilon$ | Exact group-algebra match | Max character eval err |
|---|---|---|---|---|
| `1` | `[0, 1]` | `1` | `True` | `6.265e-15` |
| `1` | `[0, 1]` | `-1` | `True` | `6.729e-15` |
| `2` | `[2]` | `1` | `True` | `1.404e-15` |
| `2` | `[2]` | `-1` | `True` | `1.423e-15` |
| `3` | `[3]` | `1` | `True` | `1.423e-15` |
| `3` | `[3]` | `-1` | `True` | `1.443e-15` |

## 4. W3-3: Cyclotomic Factorization & Prime Valuation Bound (`§38.3`)

- **Standing:** `exact_polynomial_ring_Z_x`

| $h$ | Exact $\mathbb{Z}[x]$ identity | Max complex root err | Prime valuations (`v_l(h) <= v_l(q_w - 1)`) |
|---|---|---|---|
| `2` | `True` | `1.225e-16` | `l=2: 1 <= 2 (True)` |
| `3` | `True` | `4.441e-16` | `l=3: 1 <= 1 (True)` |
| `4` | `True` | `2.220e-16` | `l=2: 2 <= 3 (True)` |
| `5` | `True` | `0.000e+00` | `l=5: 1 <= 1 (True)` |
| `6` | `True` | `8.882e-16` | `l=2: 1 <= 2 (True), l=3: 1 <= 1 (True)` |
| `7` | `True` | `1.256e-15` | `l=7: 1 <= 1 (True)` |
| `8` | `True` | `1.332e-15` | `l=2: 3 <= 4 (True)` |
| `12` | `True` | `1.831e-15` | `l=2: 2 <= 3 (True), l=3: 1 <= 1 (True)` |
| `15` | `True` | `3.553e-15` | `l=3: 1 <= 1 (True), l=5: 1 <= 1 (True)` |
| `24` | `True` | `7.119e-15` | `l=2: 3 <= 4 (True), l=3: 1 <= 1 (True)` |

## 5. W3-4: Selmer Ramification Invariance (`§38.2`)

- **Standing:** `exact_rational`

| Ramification $e$ | $L_0$ | $L_{\text{ext}}$ | Normalized $\mathcal{O}$ | Normalized $\mathcal{O}_0$ | $\le$ holds |
|---|---|---|---|---|---|
| `1` | `11` | `11` | `11` | `11` | `True` |
| `1` | `11` | `10` | `10` | `11` | `True` |
| `2` | `11` | `22` | `11` | `11` | `True` |
| `2` | `11` | `21` | `21/2` | `11` | `True` |
| `3` | `11` | `33` | `11` | `11` | `True` |
| `3` | `11` | `32` | `32/3` | `11` | `True` |
| `4` | `11` | `44` | `11` | `11` | `True` |
| `4` | `11` | `43` | `43/4` | `11` | `True` |
| `6` | `11` | `66` | `11` | `11` | `True` |
| `6` | `11` | `65` | `65/6` | `11` | `True` |

## 6. Remaining Open Wall 3 Automorphic Gaps

1. All-Schwartz Siegel-Weil unfolding identity [75, Sec 52, Thm 5] on Liu's concrete adelic mixed realization Phi_{g,g'}
2. Archimedean formal-degree projection strict positivity d_lambda^{-1} ||p_lambda P||^2 > 0 for the concrete discrete-series harmonic P
3. Connecting concrete adelic Hecke/RT1 period coordinates and integral completion cost C9 directly into PartsIItoVThreePillarWitness
