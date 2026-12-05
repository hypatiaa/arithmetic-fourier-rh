import FirstSampleGridReduction
import Zeta.Gamma.LogGammaEM

/-! Stable Stirling model for the complex value of the first functional-equation factor. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample

open scoped Nat Real
open Complex Complex.Stirling

def chiExponent : ℂ :=
  s₀ * ((Real.log (2 * π) : ℂ) + (π : ℂ) * I / 2) - logGammaStirling 1 s₀

def chiRemainder : ℂ := logGammaRemainderIoi 1 s₀

def chiDenominatorPerturbation : ℂ := exp ((π : ℂ) * I * s₀)

private theorem sample_re_pos : 0 < s₀.re := by rw [sample_re]; norm_num

private theorem sample_norm_lower : (10^12 : ℝ) ≤ ‖s₀‖ := by
  have h := Complex.abs_im_le_norm s₀
  rw [sample_im, abs_of_nonneg (by norm_num)] at h
  exact (by norm_num : (10^12 : ℝ) ≤ 12000701331193 / 4).trans h

theorem chi_stirling_product :
    chi s₀ * (1 + chiDenominatorPerturbation) = exp (chiExponent - chiRemainder) := by
  have ho (n : ℕ) : s₀ ≠ 2 * n + 1 := by
    intro h
    have hm := congrArg Complex.im h
    norm_num [sample_im, Complex.add_im, Complex.mul_im] at hm
  let z : ℂ := (π : ℂ) * s₀ / 2
  have hexp : exp (z * I) * (2 * cos z) = 1 + chiDenominatorPerturbation := by
    rw [Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show z * I + -z * I = 0 by ring,
      Complex.exp_zero, add_comm, chiDenominatorPerturbation]
    congr 2
    unfold z
    ring
  have hγ : Gamma s₀ ≠ 0 := Gamma_ne_zero_of_re_pos sample_re_pos
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  calc
    _ = exp (z * I) * (2 * (chi s₀ * cos z)) := by rw [← hexp]; ring
    _ = exp (z * I) * (((2 * π : ℂ) ^ s₀) / Gamma s₀) := by
      rw [show chi s₀ * cos z = (2 * π : ℂ) ^ s₀ / (2 * Gamma s₀) by exact chi_mul_cos ho]
      field_simp
    _ = _ := by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hπ),
        ← Complex.ofReal_log (by positivity), ← Complex.cexp_logGamma sample_re_pos,
        ← Complex.exp_sub, ← Complex.exp_add, chiExponent, chiRemainder,
        logGamma_eq_stirling_add_remainder (M := 1) (by norm_num) sample_re_pos]
      congr 1
      unfold z
      ring

private theorem chi_remainder_small : ‖chiRemainder‖ ≤ (1 / 10^24 : ℝ) := by
  have h := norm_logGammaRemainderIoi_le' (M := 1) (by norm_num) sample_re_pos
  have hp : (6 : ℝ)^2 ≤ (2 * π)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 2
  have hcoef : (48 : ℝ) / (2 * (2 * π)^2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    norm_num at hp
    linarith
  have hsq : (10^24 : ℝ) ≤ ‖s₀‖^2 := by
    rw [show (10^24 : ℝ) = (10^12)^2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10^12) sample_norm_lower 2
  apply h.trans
  norm_num [logGammaRemainderNormBound, Nat.factorial, zpow_neg]
  calc
    _ ≤ 1 * (10^24 : ℝ)⁻¹ := by
      apply mul_le_mul hcoef (inv_anti₀ (by norm_num) hsq)
      · positivity
      · norm_num
    _ = _ := by norm_num

private theorem chi_denominator_perturbation_small :
    ‖chiDenominatorPerturbation‖ ≤ (1 / 10^26 : ℝ) := by
  have h : (100 : ℝ) ≤ π * s₀.im := by
    rw [sample_im]
    linarith [Real.pi_gt_three]
  have hpow : (2 : ℝ)^100 ≤ Real.exp 100 := by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 100
  rw [chiDenominatorPerturbation, Complex.norm_exp,
    show ((π : ℂ) * I * s₀).re = -(π * s₀.im) by simp [Complex.mul_re, Complex.mul_im]]
  calc
    _ ≤ Real.exp (-100) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 100)⁻¹ := Real.exp_neg _
    _ ≤ ((2 : ℝ)^100)⁻¹ := inv_anti₀ (by norm_num) hpow
    _ ≤ _ := by norm_num

theorem chi_stirling_model_error (h : ‖exp chiExponent‖ ≤ 1) :
    ‖chi s₀ - exp chiExponent‖ ≤ (1 / 10^23 : ℝ) := by
  let d := chiDenominatorPerturbation
  let a := exp chiExponent
  have hd : ‖d‖ ≤ (1 / 10^26 : ℝ) := chi_denominator_perturbation_small
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + d‖ := by
    have h' := norm_sub_le ((1 : ℂ) + d) d
    rw [add_sub_cancel_right, norm_one] at h'
    linarith
  have hr := chi_remainder_small
  have he : ‖exp (-chiRemainder) - 1‖ ≤ (2 / 10^24 : ℝ) := by
    have h' := Complex.norm_exp_sub_one_le (x := -chiRemainder) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h'
    linarith
  have hf : (chi s₀ - a) * (1 + d) = a * (exp (-chiRemainder) - 1 - d) := by
    rw [sub_mul, chi_stirling_product, sub_eq_add_neg chiExponent, Complex.exp_add]
    dsimp [a]
    ring
  have hg : ‖chi s₀ - a‖ * ‖(1 : ℂ) + d‖ ≤ (3 / 10^24 : ℝ) := by
    rw [← norm_mul, hf, norm_mul]
    have h' := norm_sub_le (exp (-chiRemainder) - 1) d
    have ht : ‖exp (-chiRemainder) - 1 - d‖ ≤ (3 / 10^24 : ℝ) := by linarith
    exact (mul_le_mul h ht (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  nlinarith [mul_le_mul_of_nonneg_left hden (norm_nonneg (chi s₀ - a))]

end FVLT.PhaseAwarePanels.FirstSample
