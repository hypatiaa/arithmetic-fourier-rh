import LiuSpineHoles
import SquareRootCancellationRoutes

/-!
# Unified Liu–Sernau and Square-Root Cancellation RH Assembly

Standalone master assembly uniting:
  - **Route A:** Baiying Liu (`arXiv:2611.38136v1`, 27 Nov 2026) / Sernau `[65]` /
    Alpöge `[3]` 6-part spine (`PartVI_CutoffAndBoxClosure`), and
  - **Routes B1–B6:** Streamlined square-root cancellation / FVLT criteria
    (`OneSidedRieszUpper`, `OneSidedDyadicPrime`, `OneSidedFourierScalar`,
    `CoherentEnergyGrowth`, `VCancellation`, `FareyFirstHarmonic`).

All pruned Alpöge-v1 branches (Wilson/Dieudonné cohomology, Harder–Narasimhan
slopes, character-box/zero-density `ch_core`/`mollM_norm_le`, Siegel–Klingen forms)
are omitted from this assembly while remaining preserved untouched in the Proof Atlas.

Patching ANY single constructor of `RHClosurePatch` compiles directly to Mathlib's
`RiemannHypothesis` via `riemannHypothesis_of_patch`.

Attribution:
- Mathematical sources: Baiying Liu (`arXiv:2611.38136v1`), Sernau `[65]`,
  Alpöge `[3]`, `saphir` (Ratioque / FVLT), Astra, Opus, Vision.
-/

noncomputable section

namespace RHAssembly

open Filter Asymptotics
open RHAssembly.LiuSpine
open RHAssembly.SquareRoot

/-- Single-slot closure union: supplying ANY one of the seven routes closes the
entire Lean 4.35.0 assembly directly to Mathlib's `RiemannHypothesis`. -/
inductive RHClosurePatch : Prop where
  | liuSpine (R_prime : ℕ → ℝ → ℝ) (h : PartVI_CutoffAndBoxClosure R_prime)
  | oneSidedRiesz (h : OneSidedRieszUpper)
  | oneSidedDyadic (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (h : OneSidedDyadicPrime σ)
  | oneSidedFourierScalar (B : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (h : OneSidedFourierScalar B σ)
  | coherentEnergy (B : ℕ) (h : CoherentEnergyGrowth B)
  | crystalSlabV (hV : Ratioque.CrystalBridge.VCancellation)
  | fareyFirstHarmonic (H : ℕ → ℂ)
      (hdiff : ∃ B : ℝ, ∀ n : ℕ, 2 ≤ n → ‖Ratioque.CrystalBridge.mertens n - H n‖ ≤ B)
      (hH : ∀ ε : ℝ, 0 < ε → H =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) + ε)))

/-- Master conditional closure theorem: any patch `p : RHClosurePatch` compiles
directly to Mathlib's `RiemannHypothesis` with only standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). -/
theorem riemannHypothesis_of_patch (p : RHClosurePatch) : RiemannHypothesis := by
  cases p with
  | liuSpine _ h => exact riemannHypothesis_of_liu_spine h
  | oneSidedRiesz h => exact rh_of_one_sided_riesz h
  | oneSidedDyadic _ hσ h => exact rh_of_one_sided_dyadic hσ h
  | oneSidedFourierScalar B _ hσ h => exact rh_of_one_sided_fourier_scalar B hσ h
  | coherentEnergy B h => exact rh_of_coherent_energy B h
  | crystalSlabV hV => exact rh_of_crystal_slab_V hV
  | fareyFirstHarmonic H hdiff hH => exact rh_of_farey_first_harmonic H hdiff hH

/-- Equivalence confirming no mathematical strength is added or lost by wrapping
the assembly in `RHClosurePatch`. -/
theorem riemannHypothesis_iff_patch : RiemannHypothesis ↔ RHClosurePatch :=
  ⟨fun hRH => RHClosurePatch.oneSidedRiesz (rh_iff_one_sided_riesz.mp hRH),
   riemannHypothesis_of_patch⟩

end RHAssembly
