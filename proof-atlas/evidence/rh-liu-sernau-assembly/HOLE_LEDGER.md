# Hole Ledger — Liu–Sernau Spine vs. Square-Root Cancellation Routes

Standalone Lean 4.35.0 assembly (`RH_LIU_SERNAU_ASSEMBLY_20261201`) compiled anew across `7` assembly modules (`7` pinned dependency modules + `Verified.olean`) with `-DwarningAsError=true`, `Axiom audit PASS 46` (`propext`, `Classical.choice`, `Quot.sound` only), and `LeanChecker` `replayFromImports` (`REPLAY.txt`, SHA-256 `abb28fd17fdce16efbf37aadc0498f0f214ff7a414baf6d47d54ee202d9fd8df`).

> **Epistemic Status:** Conditional proof-assembly harness only. Every remaining unformalized theorem or open analytic bound enters explicitly as a typed Lean `structure` or `Prop` hypothesis (`0` `sorry`, `0` custom `axiom`). Patching any single constructor of `RHAssembly.RHClosurePatch` compiles directly to Mathlib's `RiemannHypothesis`.

---

## 1. Alpöge-v1 Branches Omitted Here (Preserved Untouched in Proof Atlas)

Per Baiying Liu's architecture (*On a complete written proof of the Riemann Hypothesis*, `arXiv:2611.38136v1`, 27 Nov 2026; following Sernau `[65]` and Alpöge `[3]`), a full 603-page keyword census established zero occurrences (`0`) of the following Alpöge-v1 branches, so this streamlined assembly omits them (while **leaving the Proof Atlas and FVLT Kernel Atlas untouched**):

- Wilson / Dieudonné cohomology (`ZMod.wilsons_lemma` tower machinery)
- Harder–Narasimhan slopes (`SlopeIneq`)
- Character-box / zero-density chains (`Deduction.ch_core`, `ZD.mollM_norm_le`, `everyCharacter_of_row`, `allChi`)
- Siegel–Klingen forms

---

## 2. Already Proved & Kernel-Replayed Assembly Links (46 Theorems)

Pinned dependencies:
- Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (Lean `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
- `Verified.olean` (`CONDUCTOR_BRIDGE_B1_ASTRA_20261128/.build/Verified.olean`, SHA-256 `34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`)
- `CyclotomicFibreReduction.lean` (`da09618702e187e1f090bb30f124276de45bb1f6027673a4e843df205bf1f044`, 4 theorems)
- `CovolumeCancellation.lean` (`a1aadd113f95b1772b613544318bb0c0e4bfd255db57a3cc95c4ffe36cc0f4f5`, 6 theorems)
- `OneSidedMellinBridge.lean` (`4c8b3610b084d63278bf6a16384d2a0182073fee3f8dedc60663a6d2e785b32e`, 5 theorems)
- `PrimeSwitch.lean` (`c04b67d77e4a1f943847e0aed5889a44d374446b0cc64fd3ec7839d8e5f8fd15`)
- `QuotientInterior.lean` (`268ba7a17566696c74d9ba62318be86b403dfcea8fe578a1d58b73c39ec9cce3`)
- `FiniteHurstTransfer.lean` (`b4bca0ba4f1f626f28dcc11ef2ca3af3db6fe0ab254472524b9660316478177f`, 6 theorems)
- `CrystalBridge.lean` (`09be0284432a0026e184cd57349f8f1f17ba761d9485e095269f40bc7313d6ab`)

| Module (SHA-256) | Theorem | What Is Kernel-Verified |
|---|---|---|
| `LiuSpineHoles.lean` (`e908478853af2cf701886519c0707ad54d3a26652fadb6796cb93b319d4eab14`) | `integer_remainder_of_parts_II_to_V` | Chains `Prop 23.1`, scale cancellation, `Prop 5.3`, covolume isolation, and `Prop 47.1` integer explicit bound |
| `LiuSpineHoles.lean` | `absorb_const_into_rpow` | Absorbs `(2 * (64*φ + 3) + C_step)` into `y^(β - 1)` above explicit cutoff `X0` |
| `LiuSpineHoles.lean` | `part_vi_rule_of_spine` | Converts `PartVI_CutoffAndBoxClosure` into `OneSidedMellinBridge.LiuPartVINonvanishingRule` |
| `LiuSpineHoles.lean` | `riemannHypothesis_of_liu_spine` | `PartVI_CutoffAndBoxClosure R_prime → RiemannHypothesis` |
| `LiuSpineHoles.lean` | `liu_modulus_anchor` | Re-exports `φ(18480)=3840`, `8∣18480`, `9239%8=7`, `Coprime 9239 18480`, `Prime 9239`, `64*3840+3=245763` |
| `SquareRootCancellationRoutes.lean` (`88fd622747a992b8c776e042a8b3d1cf23b416a5f450fa0a6de2c8d02be325b8`) | `rh_of_one_sided_riesz` / `rh_iff_one_sided_riesz` | Untwisted one-sided Riesz prime remainder `⇔ RiemannHypothesis` |
| `SquareRootCancellationRoutes.lean` | `rh_of_one_sided_dyadic` | One-sided `realDyadicPrimeError` (`σ = ±1`) `→ RiemannHypothesis` |
| `SquareRootCancellationRoutes.lean` | `rh_of_one_sided_fourier_scalar` | One-sided `S B n` (`σ = ±1`) `→ RiemannHypothesis` |
| `SquareRootCancellationRoutes.lean` | `rh_of_coherent_energy` | `CoherentEnergyBounds.energy (S B) B X ≤ C X^(1+δ)` `→ RiemannHypothesis` |
| `SquareRootCancellationRoutes.lean` | `rh_of_crystal_slab_V` | Untwisted prime-to-six crystal slab `V(x) = O_ε(x^(1/2+ε))` `→ RiemannHypothesis` |
| `SquareRootCancellationRoutes.lean` | `rh_of_farey_first_harmonic` | `O(1)` Farey first-harmonic Mertens approximant `H(n) = O_ε(n^(1/2+ε))` `→ RiemannHypothesis` |
| `SquareRootCancellationRoutes.lean` | `finite_range_dyadic_band_evidence` | Finite-range band bound `X ≤ 10^16` under `HurstFiniteMertens` (NOT asymptotic RH) |
| `SquareRootCancellationRoutes.lean` | `finite_range_common_interior_evidence` | Finite-range shell bound `B ≤ 10^8` under `HurstFiniteMertens` (NOT asymptotic RH) |
| `MainAssembly.lean` (`4d4b6ac9ea0040ee84c8ee1429781a2474c7ca1ca7a3fe7a3f475cac036dbdc3`) | `riemannHypothesis_of_patch` / `riemannHypothesis_iff_patch` | Any single `RHClosurePatch` constructor `⇔ RiemannHypothesis` |
| `PatchWorkspace.lean` (`8ab398ea888662b38bb1b7cbefdcd59097258131fa03ed7cd2e6a04d6621f132`) | `rh_from_active_patch` | Active closure endpoint consuming any `RHClosurePatch` term |
| `PartVIClosure.lean` (`b52289b051eea216cc7f8363aab9b80a30cb0f0637610153f6372b1f9d2b98eb`) | `liuLambda_nonneg` / `liuLambda_le_two_vonMangoldt` | Concrete prime weight `λ_{q0}` bounds from `|chi n| ≤ 1` |
| `PartVIClosure.lean` | `liuRemainder_step_le` | **Hole 1 closed (`Prop 47.1`, p. 550):** `R(y) - R(⌊y⌋) ≤ 2(log 4 + 4)/y` (`y ≥ 2`) via `Chebyshev.psi_le_const_mul_self` |
| `PartVIClosure.lean` | `liuRemainder_head_le` | **Hole 2 closed (`Lemma 46.1`, p. 547):** explicit bound `M ≥ 0` on `(1, X0]` |
| `PartVIClosure.lean` | `prop_5_3_index_and_rank_bounds` | **Hole 3 closed (`Prop 5.3`, p. 31):** `(1 - 4/b²) D ≥ D/2` and `0 ≤ I0 ≤ 30 L` for `b ≥ 3`, `B = log b ≥ 128` |
| `PartVIClosure.lean` | `section_45_short_vector_bound` | **Hole 4 closed (`§45`, p. 546):** `s (2 x1² b² + b) ≤ D b` from `s ≤ 4 D / b²`, `x1⁴ ≤ b`, `b ≥ 128` |
| `PartVIClosure.lean` | `prop_46_2_three_lines_exponent` | **Hole 5 closed (`Prop 46.2`, p. 548):** convexity exponent `2 κ (1 - λ) - λ ≤ -5(β - 1/2)/12` |
| `PartVIClosure.lean` | `prop_46_2_bad_prime_avoidance` | **Hole 6 closed (`Prop 46.2`, p. 549):** divergent `∑_{d∈P} 1/d` avoids convergent `B` |
| `PartVIClosure.lean` | `part_vi_closure_of_reduced` / `riemannHypothesis_of_reduced_liu_spine` | Compiles `ReducedLiuCoreHoles` (eliminating `h_diff`, `h_head`, `hn_half`, `hI0_nonneg`, `hI0`, `hL_nonneg`, `hsb`) into `RiemannHypothesis` |
| `EllipticPrimeRoles.lean` (`2cefba572ae88290d7725d17462a0486e88dd8ac68ab8ef37ff493c78cdc09c8`) | `curve37a1_invariants` / `curve37a1_rational_points_on_curve` / `curve37a1_level_prime_iff` | Group D `WeierstrassCurve ℤ` model `37a1` (`c4=48`, `c6=-216`, `Δ=37`), rational multiples `P..5P`, unique level prime `p=37` |
| `EllipticPrimeRoles.lean` | `curve37a1_traces_and_hasse_small` / `curve37a1_supersingular_and_ordinary_examples` | Kernel-checked `p × p` grid counts, Frobenius traces `a_p`, Hasse bounds `a_p² ≤ 4p` (`p = 2..37`), supersingular vs. ordinary primes |
| `EllipticPrimeRoles.lean` | `frame_prime_chain` / `curve37a1_good_on_all_liu_frame_primes` | Frame nesting `PrimeSwitch (6) ⊆ Liu (18480) ⊆ FVLT CAT(0) (30030)`; `37a1` has good reduction on all Liu frame primes |
| `EllipticPrimeRoles.lean` | `abs_legendreSym_le_one` / `quadratic_twist_split_inert_ramified` / `liuLegendre_step_and_head_closed` / `rh_of_legendre_liu_core` | Unified `legendreSym` quadratic twist dichotomy linking Group D twists to Liu's `liuRemainder` (`Prop 47.1` & `Lemma 46.1` closed; wired to `RiemannHypothesis`) |
| `PartVIMellinAndBox.lean` (`b86f28c5f18262a8cff2dca816f438962f83e598e06d45ec57b810449ddaa353`) | `mellin_const_Ioi_one` / `liu_eq_106_algebraic_identity` / `liu_eq_106_numerator_vanishes_at_one` / `liu_residue_pos_on_real_interval` | Mellin integral `(s - 1)⁻¹`, eq. `(106)` algebraic identity, removable pole at `s = 1`, and positive real-interval residue |
| `PartVIMellinAndBox.lean` | `prop_46_2_markov_bad_count` / `prop_46_2_dyadic_reciprocal_summable` / `prop_46_2_existence_of_good_prime` | `Prop 46.2` Markov counting + dyadic-shell `∑ 1/d < ∞` from `#{d ≤ X : d ∈ B} ≤ C X^{1-δ}` + good-prime selection |
| `PartVIMellinAndBox.lean` | `rh_of_separated_liu_holes` (`SeparatedLiuHoles → RiemannHypothesis`) | Separates classical textbook Part VI inputs from Liu's `parts_II_to_V_witness`, dispatching to `RiemannHypothesis` |

---

## 3. Sage 10.9 Audits (`arXiv:2611.38136v1`, Parts II–V & §§4–5)

- **Detailed Parts II–V & Appendices A–E Audit:** See `PARTS_II_TO_V_AUDIT.md` (`33,393` B, SHA-256 `9ccf8657771f2a1732b39f114093c74407607e862920d4c4a31923a31601ba13`, Sage 10.9 `session: 35bcc1044f7443388b9c0fed5659350b`).
  - **Verified internally coherent:** Exact `-m R` Bargmann Schur-jet + `N^{-|Φ_a| a}` + `c_B` cancellation; `(n - D)(A + L) ≤ 0` holds regardless of `sign(R)`; `κ`-dependent twist `ξ_κ` is cleanly isolated from `Cov(y)`, `Ind(y)`, `G_1`, and `H_{chain}` via all-twist `U_κ, U_{\bar{κ}}` and acyclic level-raising ordering; PDF font-coordinate inspection clarified `q1 = 3 * L0 * Q * q0` (baseline `3 · L0`, matching `p. 24`, `p. 28`, `p. 598`, NOT `3^{L0}`).
  - **Main formalization bottlenecks:** External automorphic/Galois citations (`[10, 11, 19, 28, 33, 40, 51, 68, 76, 77]`, including BLGGT `[11]` at `ℓ = 2`), integral `p`-adic Hodge theory (`Appendices A–E`), deep period nonvanishing/injectivity (`§33–43`), and orbital truncation / Smith colength bounds (`§10–15`, `§20.2–21`).
- **Scale Hierarchy Check (`session: 54b7d26060604a36bbdb922131c7f118`):** Asymptotically consistent for `0 < ε < 1/100` (`1 + 2b² ≤ b³` and `64b ≤ (b-1)²` kernel-verified in `PartVIClosure.lean`), with astronomically large finite crossover thresholds (`x ≳ 10^{10^8}` for `ε = 1/200`).

---

## 4. Remaining Open Patch Slots (What Must Be Supplied to Close RH)

### Route A — Baiying Liu (`arXiv:2611.38136v1`) / Sernau `[65]` Core (`ReducedLiuCoreHoles`)
Now that `PartVIClosure.lean` eliminates the 6 elementary/analytic sub-holes, inhabiting `ReducedLiuCoreHoles` requires ONLY:
1. **Parts II–V geometric/automorphic witnesses (`∀ y ≥ X0` at `x = ⌊y⌋`):**
   - Definite/automorphic theta-lift construction, spectral positivity `Prop 23.1`, height bound `j_Z ≤ D(b_p + L - A)`, `j_gamma ≤ b_p`, `b_p ≤ L`,
   - Archimedean covolume upper bound `Cov(y) ≤ c ≤ n_d(A - m R + L)` with `(1 - 4/b_p²) D ≤ n_d ≤ D` and `m ≥ √x`,
   - Determinant-index bound `δ ≤ D I0` and `B = log b_p ≤ 2 x^ε`,
   - Fixed-modulus PNT decay `|R_{q0, x1}| ≤ x^{-2}` and `|R_{1, x1}| ≤ x^{-2}`.
2. **Part VI Mellin & Twist-Box Exclusion (`Lemma 46.1` + `Prop 46.2`):**
   - Full proof that `0 ≤ (-1) * (x * liuRemainder q0 (chi d) (c_sub d) x) * x^{-β} + C` forces `riemannZeta s ≠ 0` on `{β < Re s, |Im s| ≤ H0}` via the theta functional equation / `Prop 46.2` average over `d ≤ X`.

### Routes B1–B6 — Direct Square-Root Cancellation / FVLT Criteria (`RHAssembly.SquareRoot`)
Each bypasses Liu's Parts II–V (`SO(2,4) × Sp_4`, covolume, product formula) completely and requires **one single analytic input**:
- **B1 (`oneSidedRiesz`):** `∀ ε > 0, ∃ C, ∀ x > 1, 0 ≤ (-1) * rieszError x * x^(-(1/2+ε)) + C`
- **B2 (`oneSidedDyadic`):** `∀ ε > 0, ∃ C ≥ 0, ∀ᶠ X in atTop, -(C X^(1/2+ε)) ≤ σ * realDyadicPrimeError X` (`σ = ±1`)
- **B3 (`oneSidedFourierScalar`):** `∀ ε > 0, ∃ C ≥ 0, ∀ᶠ n in atTop, -(C n^(1/2+ε)) ≤ σ * S B n` (`σ = ±1`)
- **B4 (`coherentEnergy`):** `∀ δ > 0, ∃ C ≥ 0, ∀ X ≥ 1, energy (S B) B X ≤ C X^(1+δ)`
- **B5 (`crystalSlabV`):** `∀ ε > 0, V =O[atTop] (fun x => x^(1/2+ε))` (prime-to-six dyadic crystal slab `V(x)`)
- **B6 (`fareyFirstHarmonic`):** any `H : ℕ → ℂ` within `O(1)` of `mertens` satisfying `H =O[atTop] (n^(1/2+ε))`

---

## 5. Finite-Range Evidence vs. Uniform RH

`FiniteHurstTransfer.band_bound` (`|band 6 X| ≤ 1.352 √X` for `X ≤ 10^16`) and `FiniteHurstTransfer.common_interior_bound` (`|∑ c_n| ≤ 2.352 B` for `B ≤ 10^8`) are **finite-range conditional checks** under `HurstFiniteMertens`. They are exported for calibration and testing only and do **not** imply asymptotic `RiemannHypothesis`.
