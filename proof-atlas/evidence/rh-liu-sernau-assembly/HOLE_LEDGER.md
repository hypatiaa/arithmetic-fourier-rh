# Hole Ledger — Liu–Sernau Spine vs. Square-Root Cancellation Routes

Standalone Lean 4.35.0 assembly (`RH_LIU_SERNAU_ASSEMBLY_20261201`) compiled anew with `-DwarningAsError=true`, `Axiom audit PASS 17` (`propext`, `Classical.choice`, `Quot.sound` only), and `LeanChecker` `replayFromImports` (`REPLAY.txt`, SHA-256 `dfb523b8fab64ca704a856ccb858f94e9b63a3f8fe1fe0519f3bf1c39b172213`).

> **Epistemic Status:** Conditional proof-assembly harness only. Every unformalized theorem or open analytic bound enters explicitly as a typed Lean `structure` or `Prop` hypothesis (`0` `sorry`, `0` custom `axiom`). Patching any single constructor of `RHAssembly.RHClosurePatch` compiles directly to Mathlib's `RiemannHypothesis`.

---

## 1. Alpöge-v1 Branches Omitted Here (Preserved Untouched in Proof Atlas)

Per Baiying Liu's architecture (*On a complete written proof of the Riemann Hypothesis*, `arXiv:2611.38136v1`, 27 Nov 2026; following Sernau `[65]` and Alpöge `[3]`), a full 603-page keyword census established zero occurrences (`0`) of the following Alpöge-v1 branches, so this streamlined assembly omits them (while **leaving the Proof Atlas and FVLT Kernel Atlas untouched**):

- Wilson / Dieudonné cohomology (`ZMod.wilsons_lemma` tower machinery)
- Harder–Narasimhan slopes (`SlopeIneq`)
- Character-box / zero-density chains (`Deduction.ch_core`, `ZD.mollM_norm_le`, `everyCharacter_of_row`, `allChi`)
- Siegel–Klingen forms

---

## 2. Already Proved & Kernel-Replayed Assembly Links (17 Theorems)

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

---

## 3. Remaining Open Patch Slots (What Must Be Supplied to Close RH)

### Route A — Baiying Liu (`arXiv:2611.38136v1`) / Sernau `[65]` Spine (`RHAssembly.LiuSpine`)
To inhabit `RHClosurePatch.liuSpine R_prime h` (`PartVI_CutoffAndBoxClosure R_prime`), a patch must supply for every `1/2 < β < 1` and `H0 > 0`:
1. **`PartII_to_V_IntegerScaleInput R_prime d (Nat.floor y) ε φ`** (`∀ y ≥ X0`):
   - Automorphic theta-lift setup & spectral positivity (`0 ≤ c + 2δ + s(b_short + j_γ) + j_Z`, Liu Prop 23.1),
   - Height/dimension upper bounds `j_Z ≤ D(b + L - A)`, `s(b_short + j_γ) ≤ D b`, `b ≤ L`,
   - Archimedean covolume upper bound `c ≤ n(A - m R + L)` with `n ≥ D/2` (codimension/rank of translated lifts) and `δ ≤ D I0` with `I0 ≤ 30 L`, `L = f a B^4`, `B ≥ 128`, `B ≤ 2 x^ε`,
   - Chain-length `m ≥ √x` and auxiliary prime-remainder bounds `|R_q0_x1| ≤ x^(-2)`, `|R_1_x1| ≤ x^(-2)`.
2. **Part VI Analytic Closure (`PartVI_CutoffAndBoxClosure`)**:
   - Integer-to-real cutoff variation bound `R_prime d y - R_prime d ⌊y⌋ ≤ C_step / y` (`y ≥ X0`),
   - Compact interval head bound `R_prime d y ≤ M` on `(1, X0]`,
   - Liu Lemma 46.1 + Proposition 46.2 twist/zero-free box exclusion showing the resulting global one-sided bound forces `riemannZeta s ≠ 0` on `{β < Re s, |Im s| ≤ H0}`.

### Routes B1–B6 — Direct Square-Root Cancellation / FVLT Criteria (`RHAssembly.SquareRoot`)
Each bypasses Liu's Parts II–V (`SO(2,4) × Sp_4`, covolume, product formula) completely and requires **one single analytic input**:
- **B1 (`oneSidedRiesz`):** `∀ ε > 0, ∃ C, ∀ x > 1, 0 ≤ (-1) * rieszError x * x^(-(1/2+ε)) + C`
- **B2 (`oneSidedDyadic`):** `∀ ε > 0, ∃ C ≥ 0, ∀ᶠ X in atTop, -(C X^(1/2+ε)) ≤ σ * realDyadicPrimeError X` (`σ = ±1`)
- **B3 (`oneSidedFourierScalar`):** `∀ ε > 0, ∃ C ≥ 0, ∀ᶠ n in atTop, -(C n^(1/2+ε)) ≤ σ * S B n` (`σ = ±1`)
- **B4 (`coherentEnergy`):** `∀ δ > 0, ∃ C ≥ 0, ∀ X ≥ 1, energy (S B) B X ≤ C X^(1+δ)`
- **B5 (`crystalSlabV`):** `∀ ε > 0, V =O[atTop] (fun x => x^(1/2+ε))` (prime-to-six dyadic crystal slab `V(x)`)
- **B6 (`fareyFirstHarmonic`):** any `H : ℕ → ℂ` within `O(1)` of `mertens` satisfying `H =O[atTop] (n^(1/2+ε))`

---

## 4. Finite-Range Evidence vs. Uniform RH

`FiniteHurstTransfer.band_bound` (`|band 6 X| ≤ 1.352 √X` for `X ≤ 10^16`) and `FiniteHurstTransfer.common_interior_bound` (`|∑ c_n| ≤ 2.352 B` for `B ≤ 10^8`) are **finite-range conditional checks** under `HurstFiniteMertens`. They are exported for calibration and testing only and do **not** imply asymptotic `RiemannHypothesis`.
