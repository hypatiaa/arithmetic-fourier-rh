import Zeta.Main
import R5MeromorphicOrderBridge

/-!
# R5 at every certified positive zero below height 10011

Imports the Mercuri–Mehta kernel certificate and the FVLT R5 bridge in the
same Lean environment. The interval is strict at both ends.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace RHConnections.R5CertifiedHeight

open CoherentEnergyMeasure CoherentEnergyRotated R5Resonance

/-- Every zero with `0 < ρ.im < 10011` has the certified real part and
meromorphic order needed by the FVLT resonance theorem. -/
theorem zero_on_line_and_order_one_10011 {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hρ : ρ.im ∈ Set.Ioo 0 10011) :
    ρ.re = 1 / 2 ∧ meromorphicOrderAt riemannZeta ρ = 1 := by
  have htrivial : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have him : ρ.im = 0 := by rw [hn]; norm_num [Complex.mul_im]
    exact (ne_of_gt hρ.1) him
  have hone : ρ ≠ 1 := by
    intro he
    have him : ρ.im = 0 := by simp [he]
    exact (ne_of_gt hρ.1) him
  exact ⟨Zeta.riemannHypothesisUpTo_10011 ρ hz htrivial hone
      (by simpa [abs_of_pos hρ.1] using hρ.2),
    Zeta.simpleZerosUpTo_10011 ρ hz hρ⟩

/-- Both FVLT R5 lower bounds at every actual positive-imaginary zeta zero
below 10011, using the rotation `t = -ρ.im`. -/
theorem energy_limsup_10011 {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hρ : ρ.im ∈ Set.Ioo 0 10011) :
    let t := -ρ.im
    (resonanceThreshold ρ ≤ Filter.limsup
      (fun N : ℕ => ENNReal.ofReal
        (energyC (wSigmaT (1 / 2) t) 1 N / ((N : ℝ) * (Real.log N) ^ 3))) atTop) ∧
    (resonanceThreshold ρ ≤ Filter.limsup
      (fun N : ℕ => ENNReal.ofReal
        ((∫ ω, ‖D 1 N ω‖ ^ 2 ∂(primeTorusMeasureC (wSigmaT (1 / 2) t))) /
          ((N : ℝ) * (Real.log N) ^ 3))) atTop) := by
  obtain ⟨hr, hs⟩ := zero_on_line_and_order_one_10011 hz hρ
  exact energy_limsup_of_order_one hz hr hs

end RHConnections.R5CertifiedHeight
