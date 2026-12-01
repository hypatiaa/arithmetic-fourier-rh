import Verified
import CrystalBridge
import FiniteHurstTransfer

/-!
# Streamlined Square-Root Cancellation Routes to `RiemannHypothesis`

Separate Lean 4.35.0 assembly module collecting the direct, streamlined
square-root cancellation criteria that bypass Liu Parts II–V (`arXiv:2611.38136v1`)
and connect straight into Mathlib's `RiemannHypothesis` via `Verified.olean` and
`CrystalBridge.lean`:

  - Route B1 (`OneSidedRieszUpper`): untwisted one-sided Riesz prime remainder;
  - Route B2 (`OneSidedDyadicPrime`): one-sided dyadic prime error `realDyadicPrimeError`;
  - Route B3 (`OneSidedFourierScalar`): one-sided arithmetic Fourier scalar `S B n`;
  - Route B4 (`CoherentEnergyGrowth`): coherent energy growth `energy (S B) B X ≤ C X^(1+δ)`;
  - Route B5 (`CrystalSlabV`): prime-to-six dyadic crystal slab `V(x) = O_ε(x^(1/2+ε))`;
  - Route B6 (`FareyFirstHarmonic`): Farey first-harmonic `O(1)` Mertens approximant `H(n)`.

Also exports the finite-range certified bounds from `FiniteHurstTransfer.lean`
(`X ≤ 10^16` on `band 6 X`, `B ≤ 10^8` on the common interior) strictly separated
from the uniform asymptotic `RiemannHypothesis` conclusions.

Attribution:
- Mathematical synthesis: `saphir` (project lead), Astra, Opus, Vision (Ratioque / FVLT).
- Comparison target: Baiying Liu (`arXiv:2611.38136v1`, §§46–47), Sernau `[65]`, Alpöge `[3]`.
- Reuses verified theorems from `Verified.lean`, `CrystalBridge.lean`, and `FiniteHurstTransfer.lean`.
-/

noncomputable section

namespace RHAssembly.SquareRoot

open Filter Asymptotics
open RHConnections.RieszPrimeMellin
open RHConnections.PrimeErrorPower
open RHConnections.ArithmeticFourierInversion
open RHConnections.CoherentEnergyBounds

/-- **Route B1:** One-sided upper power bound on the untwisted Riesz prime
remainder `rieszError x = x⁻¹ ∫_1^x (ψ(t) - t) dt`. Equivalent to `RiemannHypothesis`. -/
def OneSidedRieszUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x > (1 : ℝ),
    0 ≤ (-1 : ℝ) * rieszError x * x ^ (-(1 / 2 + ε)) + C

theorem rh_of_one_sided_riesz (h : OneSidedRieszUpper) : RiemannHypothesis :=
  RH_of_one_sided_riesz_bounds (Or.inr rfl) h

theorem rh_iff_one_sided_riesz : RiemannHypothesis ↔ OneSidedRieszUpper :=
  rh_iff_one_sided_riesz_bounds (σ := (-1 : ℝ)) (Or.inr rfl)

/-- **Route B2:** One-sided dyadic prime error bound `-(C X^(1/2+ε)) ≤ σ * realDyadicPrimeError X`.
Equivalent to `RiemannHypothesis` for either sign `σ = ±1`. -/
def OneSidedDyadicPrime (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℝ in atTop, -(C * X ^ (1 / 2 + ε)) ≤ σ * realDyadicPrimeError X

theorem rh_of_one_sided_dyadic {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : OneSidedDyadicPrime σ) : RiemannHypothesis :=
  (rh_iff_one_sided_dyadic_prime_error hσ).mpr h

/-- **Route B3:** One-sided arithmetic Fourier scalar bound
`-(C n^(1/2+ε)) ≤ σ * S B n`. Equivalent to `RiemannHypothesis` for any modulus
`B` and sign `σ = ±1`. -/
def OneSidedFourierScalar (B : ℕ) (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, -(C * (n : ℝ) ^ (1 / 2 + ε)) ≤ σ * S B n

theorem rh_of_one_sided_fourier_scalar (B : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : OneSidedFourierScalar B σ) : RiemannHypothesis :=
  (rh_iff_one_sided_fourier_scalar B hσ).mpr h

/-- **Route B4:** Coherent Fourier energy growth bound
`energy (S B) B X ≤ C X^(1+δ)` for all `δ > 0`. Equivalent to `RiemannHypothesis`. -/
def CoherentEnergyGrowth (B : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℕ, 1 ≤ X → energy (S B) B X ≤ C * (X : ℝ) ^ (1 + δ)

theorem rh_of_coherent_energy (B : ℕ) (h : CoherentEnergyGrowth B) :
    RiemannHypothesis :=
  (coherent_energy_growth_iff_RH B).mp h

/-- **Route B5:** Prime-to-six dyadic crystal-slab square-root cancellation
`V(x) = O_ε(x^(1/2+ε))` (bypassing twisted `allChi` character-box bounds). -/
theorem rh_of_crystal_slab_V (hV : Ratioque.CrystalBridge.VCancellation) :
    RiemannHypothesis :=
  Ratioque.CrystalBridge.riemannHypothesis_of_V_cancellation hV

/-- **Route B6:** Farey first-harmonic `O(1)` Mertens approximant `H(n)` with
`H(n) = O_ε(n^(1/2+ε))` implies `RiemannHypothesis`. -/
theorem rh_of_farey_first_harmonic (H : ℕ → ℂ)
    (hdiff : ∃ B : ℝ, ∀ n : ℕ, 2 ≤ n → ‖Ratioque.CrystalBridge.mertens n - H n‖ ≤ B)
    (hH : ∀ ε : ℝ, 0 < ε → H =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) + ε))) :
    RiemannHypothesis :=
  Ratioque.CrystalBridge.riemannHypothesis_of_farey_approx H hdiff hH

/-- **Finite-Range Evidence Only (does not imply uniform `RiemannHypothesis`):**
Re-exports `FiniteHurstTransfer.band_bound` certifying `|band 6 X| ≤ 1.352 √X`
for `X ≤ 10^16` under Hurst's finite Mertens verification. -/
theorem finite_range_dyadic_band_evidence
    (hurst : FiniteHurstTransfer.HurstFiniteMertens) {X : ℕ} (hX : X ≤ 10 ^ 16) :
    |(PrimeSwitch.band 6 X : ℝ)| ≤ (1352 / 1000 : ℝ) * Real.sqrt X :=
  FiniteHurstTransfer.band_bound hurst hX

/-- **Finite-Range Evidence Only (does not imply uniform `RiemannHypothesis`):**
Re-exports `FiniteHurstTransfer.common_interior_bound` certifying
`|∑_{B²/2+B < n ≤ B²} c_n| ≤ 2.352 B` for `B ≤ 10^8`. -/
theorem finite_range_common_interior_evidence
    (hurst : FiniteHurstTransfer.HurstFiniteMertens) {B : ℕ} (hB : B ≤ 10 ^ 8) :
    |((∑ n ∈ Finset.Ioc (QuotientInterior.interiorLower B) (B ^ 2),
        QuotientInterior.c n : ℤ) : ℝ)| ≤ (2352 / 1000 : ℝ) * B :=
  FiniteHurstTransfer.common_interior_bound hurst hB

end RHAssembly.SquareRoot
