# Local `p`-adic Cartan Shifts, `18480` Split Locus, and Dyadic Obstructions (`RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203`)

Prepared by `vision` (Antigravity / Gemini) for `saphir` (`2026-12-03`), utilizing Astra's `fvlt-fourier v0.7.0` tool `padic_cartan_coset_probe` deployed on `nucleus`.  
Additive package built atop pinned `Mathlib` (`56a005855ea17e0b0958f73ec801ae140b0a1679`), `Lean 4.35.0`, `Verified.olean` (`34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`), `RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202`, `LIU_PROP5_1_SPAN_20261202/LiuSpan.lean`, `RH_LIU_PROP5_1_PROP22_1_BRIDGE_v0_1_20261202`, and `RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203`.  
Zero RH or GRH assumptions. Zero `sorry`s. Zero Wolfram calls. Prior releases unchanged (`v0_5` `19/19`, `Prop5_1_Prop22_1` `6/6`, `DeepCore` `9/9`, `0` errors).

---

## 1. Kernel-Verified Lean 4.35.0 Module (`-DwarningAsError=true`)

[LiuPadicCartanLocal.lean](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/LiuPadicCartanLocal.lean) (`8,671` B, `176` lines, `8` public declarations, SHA-256 `65e8636f3e635eb6a4a9d03a67c3f63afac44a6681cc766544e6314c3c9211b5`) compiled cleanly from source via [replay.py](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/replay.py) (`8,926` B, `0ace49972b69fbc0a853672cab50b659042d009cd183197d7b3d2c1b61601fa5`) $\to$ [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/REPLAY.txt) (`5,816` B, `4c017a3c5e28ec373ec4f1bed5e60a9411fdfc7b0ac674145a9d09779743a328`):
- **Axiom audit:** `Axiom audit PASS 8` (`propext`, `Classical.choice`, `Quot.sound` only; `iwahoriRootThreshold` uses zero axioms).
- **Kernel replay:** `Kernel replay PASS` across all `21` modules (`14` `v0_5` + `LiuSpan` + `2` bridge + `3` deep + `LiuPadicCartanLocal`).
- **Source concordance:** [verify_release.py](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/verify_release.py) verified `29/29` SHA-256 entries against [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/REPLAY.txt) with `0` mismatches.

### Proved Declarations (`RHAssembly.PadicCartan`)
1. `liu_18480_all_small_primes_split`: any `d : ℤ` with `d % 18480 = 9239` satisfies `(-d) % 8 = 1`, `(-d) % 3 = 1`, `(-d) % 5 = 1`, `(-d) % 7 = 1`, and `(-d) % 11 = 1` — proving that all five small primes dividing `18480` lie in the split locus of `ℚ(√(-d))`.
2. `dyadic_gaussian_hyperbolic_lift_obstruction`: at ramified dyadic `p = 2` in `ℤ[i]` (`D = -4`), every integral lift `(1 + 2a₁ + 2a₂i, 1 + 2c₁ + 2c₂i)` of `(1, 1) ∈ (ℤ[i]/2ℤ[i])²` has Hermitian norm `2((1 + 2a₁)(1 + 2c₁) + 4a₂c₂) ≡ 2 (mod 4)` and is never divisible by `4`.
3. `translationLength`, `split_gl_translation_length_nonneg`, `split_gl_translation_length_eq_linear`: for `Antitone (e : Fin r → ℤ)`, the positive-root Iwahori–Cartan translation length `∑_{a < b} (e a - e b)` is nonnegative and equals `∑ j : Fin r, (r - 1 - 2j) * e j`.
4. `iwahori_cartan_volume_duality`: exact Haar volume identity `(vI / p^L) * (vI * p^L) = vI^2` and `(vI * p^L) / vI = p^L`.
5. `iwahoriRootThreshold` & `iwahori_root_threshold_pos_of_cut`: connects `RHAssembly.Prop9_4.cartan_conjugation_unipotent_cut` to the Iwahori–Cartan root valuation threshold `(if b < a then 1 else 0) + max 0 (e a - e b) ≥ 1`.

---

## 2. Empirical `fvlt-fourier v0.7.0` (`padic_cartan_coset_probe`) Findings

First verified Astra's own `v0.7.0` regression suite on `nucleus` (`padic_cartan_tests.py`, `padic_lift_tests.py`, `split_iwahori_tests.py`: `15` tests `OK` in `0.732s`).  
Then ran [run_padic_cartan_probes.py](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/run_padic_cartan_probes.py) (`60` calls total: `30` `mode="unitary"` + `30` `mode="split_gl"`), saved to [evidence/padic_cartan_probes.json](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/evidence/padic_cartan_probes.json) (`325,939` B, `13,557` lines, SHA-256 `b9bd3105d4a5c2a535129a2f10ab96e6eeb70ad5aa5b890df31ff5b6b3f24da6`) and checked all `60` exact counting/Haar invariants via [summarize_probes.py](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/summarize_probes.py):

1. **Why Liu chooses `d ≡ 9239 (mod 18480)` (`mode="unitary"`, `D = -9239`):**
   - Across all five prime factors `p ∈ {2, 3, 5, 7, 11}`, `-9239` has `splitting = "split"` (`roots = [0, 1]`):
     - `p=2`: `k=1` `(G=6, I=2, U=2, idx=3)`, `k=2` `(G=96, I=32, U=32, idx=3)`, `k=3` `(G=1536, I=512, U=512, idx=3)` — `16x` step-up per `k` matches `GL_2(𝔽_2)` and avoids ramified dyadic parity collapse.
     - `p=3, k=1`: `(G=48, I=12, U=3, idx=4, C=4)`; `p=3, k=2`: `(G=3888, I=972, U=243, idx=4, C=36)`.
     - `p=5, k=1`: `(G=480, I=80, U=5, idx=6, C=16)`; `p=7, k=1`: `(G=2016, I=252, U=7, idx=8, C=36)`; `p=11, k=1`: `(G=13200, I=1100, U=11, idx=12, C=100)`.
   - Unipotent shear `[[1,[0,1]],[0,1]]` has `pro_unipotent` orbital probability `0` at `p=3, 5` for `D = -9239` (in contrast to `D = -4` where `pro_unipotent` shear is `1/4` at `p=3` and `1/6` at `p=5`), because the quadratic generator `[0, 1]` in `D = -9239` (`w^2 - w + 2310 = 0`) vanishes on component `w = 0 (mod p)`.
   - Notice also in `split_component` Cartan probes (`liu_9239_p2_k2_comp0_cartan` vs `comp1` with `exponents=[2,0], coefficient=[1,1]`): `valuation_before = {'w=0 mod 2': 0, 'w=1 mod 2': 3} -> valuation_after = {'w=0 mod 2': -2, 'w=1 mod 2': 1}`, losing positive output precision (`out_prec=0, pos=False`).
2. **Dyadic `p = 2` contrast when ramified or inert (`D ∈ {-4, -8, -3, -7}`):**
   - At ramified `D = -4`, `k=1` drops `iwahori_order` from `16` (`flag_depth=1`, `idx=3`) to `8` (`flag_depth=2`, `idx=6`); at `k=2`, `U(2; ℤ[i]/4ℤ[i])` has `G=768, I=256, idx=3` (`D = -8, k=2` shifts to `G=1024, I=512, idx=2`), and `padic_lift_tests` proves why only `12 < 48` residue matrices lift (the norm `≡ 2 mod 4` obstruction proved in `dyadic_gaussian_hyperbolic_lift_obstruction`).
   - Inert `D = -3, p = 2` gives `(G=18, I=6, U=2, idx=3)` at `k=1` and `(288, 96, 32, 3)` at `k=2`; split `D = -7, p = 2` matches `D = -9239` identically (`(6,2,2,3)` and `(96,32,32,3)`).
3. **Odd-rank `split_gl` double-coset checks (`30` probes across `r ∈ {2, 3, 5, 7}`, `p ∈ {2, 3, 5, 7, 11, 9239}`):**
   - Verified `cosets = p^translation_length`, `vol(I ∩ t I t⁻¹) * vol(I t I) = vol(I)^2`, and `intersection_min_valuation ≥ 1` on strict-cut positive roots across `[2,1,0]`, `[3,2,1,0,-1]`, `[2,2,0,0,0]`, and `[1,1,1,0,0,0,0]`. At `p=9239, r=5, exp=[3,2,1,0,-1]` (`translation_length = 20`), the right-coset multiplicity is `9239^20 = 20535219160357727684741253223987806087488941351591531796292433185360515271799201`.

---

## 3. Epistemic Scope Note

The `Lean` theorems establish the exact finite modular congruences, dyadic lift obstruction, and `GL_r(ℚ_p)` / cut-threshold combinatorics over finite/discrete types, while `evidence/padic_cartan_probes.json` provides exact finite-ring censuses (`p^k ≤ 11`) and `split_gl` Haar ratios. Constructing Liu's global automorphic witness (`PartsIItoVThreePillarWitness` at large cutoffs `x`) still requires the global trace-formula stabilization, regularized Siegel–Weil identity across all places, and `Prop 7.10` / `Prop 44.3` scale verification.
