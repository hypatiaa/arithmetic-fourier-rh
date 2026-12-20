import FullBracket
import SignedCCR
import ModeSpectator
import ModeVacuum
import ReadoutExamples

noncomputable section
set_option maxRecDepth 12000
open MvPolynomial
namespace FVLT.VacuumOperators



/-- The ambient, charge-one Virasoro commutator on every rational polynomial state. -/
theorem polynomial_virasoro_bracket (m n : ℤ) (v : Fock) :
    mode m (mode n v) - mode n (mode m v) =
      ((m : ℚ) - n) • mode (m+n) v + (if m+n = 0 then ((m : ℚ)^3-m)/12 else 0) • v := by
  apply polynomial_bracket_of_oscillators mode mode_oscillator mode_create_zero mode_deriv_zero
  change constantCoeff ((mode m (mode n vacuum) - mode n (mode m vacuum)) -
      ((m : ℚ) - n) • mode (m+n) vacuum) = _
  rw [map_sub, mode_vacuum_bracket, MvPolynomial.smul_eq_C_mul, map_mul,
    mode_vacuum_constantCoeff, mul_zero, sub_zero]

/-- The degree-two state of weight seven has the same ambient bracket coefficient
as the single oscillator at label seven. -/
theorem three_four_ambient_bracket :
    let v : Fock := X 3 * X 4
    mode 1 (mode (-1) v) - mode (-1) (mode 1 v) = (14 : ℚ) • v := by
  have raise (j : ℕ) (hj : 0 < j) (w : Fock) : mode 0 (X j * w) =
      (j : ℚ) • (X j * w) + X j * mode 0 w := by
    have h := mode_oscillator 0 (-((j : ℕ) : ℤ)) w
    rw [zero_add, oscillator_neg _ hj, Int.cast_neg, Int.cast_natCast, neg_neg] at h
    exact sub_eq_iff_eq_add.mp h
  have hv : mode 0 (1 : Fock) = 0 := by
    change mode 0 vacuum = _
    rw [mode_eq_truncMode 0 vacuum (c := vacuum.vars.sup id + 1) (by omega)]
    simp [truncMode, positiveMode_vacuum]
  have h4 := raise 4 (by decide) 1
  simp only [mul_one, hv, mul_zero, add_zero] at h4
  dsimp only
  rw [polynomial_virasoro_bracket]
  norm_num
  rw [raise 3 (by decide), h4, mul_smul_comm]
  module
end FVLT.VacuumOperators

namespace FVLT.VirasoroReadout
open VacuumOperators


/-- Apply the FVLT shell-720 readout after evaluating the full ambient bracket. -/
theorem readout_polynomial_bracket (m n : ℤ) (v : Fock) :
    oscillatorReadout (mode m (mode n v) - mode n (mode m v)) =
      (((m : ℚ) - n : ℚ) : ℂ) • oscillatorReadout (mode (m+n) v) +
        ((if m+n = 0 then ((m : ℚ)^3-m)/12 else 0 : ℚ) : ℂ) • oscillatorReadout v := by
  rw [polynomial_virasoro_bracket]
  have hadd (f g : Fock) : oscillatorReadout (f+g) = oscillatorReadout f + oscillatorReadout g := by
    unfold oscillatorReadout
    rw [map_add, map_add]
  rw [hadd, oscillatorReadout_smul, oscillatorReadout_smul]

private theorem mask_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (j k : ι) : oneParticleMask S (X j * X k) = 0 := by
  change FockCheck.oneParticle (fun i => if i ∈ S then
    (X j * X k : FockCheck.Poly ι).coeff (Finsupp.single i 1) else 0) = 0
  unfold FockCheck.oneParticle
  apply Finset.sum_eq_zero
  intro i _
  have hz : (X j * X k : FockCheck.Poly ι).coeff (Finsupp.single i 1) = 0 := by
    rw [coeff_X_mul']
    by_cases hi : j = i
    · subst j
      simp [coeff_X]
    · simp [hi]
  simp [hz]

/-- A two-oscillator monomial has zero degree-one readout after periodization,
even when the two input labels coincide modulo the shell. -/
theorem oscillatorReadout_two (j k : ℕ) :
    oscillatorReadout ((X j * X k) : Fock) = 0 := by
  unfold oscillatorReadout
  rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_X]
  change shellProjection (rename (fun i : ℕ => (i : ZMod 720)) (X j * X k)) = 0
  rw [map_mul, rename_X, rename_X]
  exact mask_two topBins _ _

/-- The degree-two weight-seven example is invisible to the conductor readout. -/
theorem three_four_bracket_readout :
    let v : Fock := X 3 * X 4
    oscillatorReadout (mode 1 (mode (-1) v) - mode (-1) (mode 1 v)) = 0 := by
  dsimp only
  rw [three_four_ambient_bracket, oscillatorReadout_smul, oscillatorReadout_two, smul_zero]
end FVLT.VirasoroReadout
