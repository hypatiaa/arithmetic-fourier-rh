import R5SimpleZeroResonance
import Mathlib.Analysis.Meromorphic.Order

/-!
# A simple zeta zero supplies the FVLT R5 lower bounds

The R5 rotation uses `uZero t = 1/2 - it`. For an upper-half-plane zero
`ρ`, the matching rotation is therefore `t = -ρ.im`.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace RHConnections.R5CertifiedHeight

open CoherentEnergyMeasure CoherentEnergyRotated R5Resonance

theorem deriv_ne_zero_of_meromorphicOrderAt_eq_one {ρ : ℂ}
    (hρ : ρ ≠ 1) (hs : meromorphicOrderAt riemannZeta ρ = 1) :
    deriv riemannZeta ρ ≠ 0 := by
  have han : AnalyticAt ℂ riemannZeta ρ :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) ρ hρ
  rw [han.meromorphicOrderAt_eq] at hs
  have horder : analyticOrderAt riemannZeta ρ = 1 := by
    cases he : analyticOrderAt riemannZeta ρ with
    | top => simp [he] at hs
    | coe n =>
      rw [he, ENat.map_natCast] at hs
      have hn : n = 1 := by exact_mod_cast hs
      simp [hn]
  have hderivOrder : analyticOrderAt (deriv riemannZeta) ρ = 0 :=
    analyticOrderAt_deriv_of_pos han (n := 0) (by simpa using horder)
  exact han.deriv.analyticOrderAt_eq_zero.mp hderivOrder

theorem rotation_eq_of_re_eq_half {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    uZero (-ρ.im) = ρ := by
  apply Complex.ext <;> simp [uZero, hr]

/-- The common R5 coefficient in the two normalized limsup lower bounds. -/
noncomputable def resonanceThreshold (ρ : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / (Real.pi ^ 2 * ‖ρ * deriv riemannZeta ρ‖ ^ 2))

/-- For a simple critical-line zero, both arithmetic and torus energies have
the same certified subsequential lower bound at the corresponding rotation. -/
theorem energy_limsup_of_order_one {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hr : ρ.re = 1 / 2)
    (hs : meromorphicOrderAt riemannZeta ρ = 1) :
    let t := -ρ.im
    (resonanceThreshold ρ ≤ Filter.limsup
      (fun N : ℕ => ENNReal.ofReal
        (energyC (wSigmaT (1 / 2) t) 1 N / ((N : ℝ) * (Real.log N) ^ 3))) atTop) ∧
    (resonanceThreshold ρ ≤ Filter.limsup
      (fun N : ℕ => ENNReal.ofReal
        ((∫ ω, ‖D 1 N ω‖ ^ 2 ∂(primeTorusMeasureC (wSigmaT (1 / 2) t))) /
          ((N : ℝ) * (Real.log N) ^ 3))) atTop) := by
  have hρ : ρ ≠ 1 := by
    intro he
    rw [he] at hr
    norm_num at hr
  have hrot := rotation_eq_of_re_eq_half hr
  have hdz := deriv_ne_zero_of_meromorphicOrderAt_eq_one hρ hs
  have hz' : riemannZeta (uZero (-ρ.im)) = 0 := by rwa [hrot]
  have hdz' : deriv riemannZeta (uZero (-ρ.im)) ≠ 0 := by rwa [hrot]
  constructor
  · simpa only [resonanceThreshold, hrot] using
      simple_zero_energy_limsup_ge (-ρ.im) hz' hdz'
  · simpa only [resonanceThreshold, hrot] using
      simple_zero_torus_energy_limsup_ge (-ρ.im) hz' hdz'

end RHConnections.R5CertifiedHeight
