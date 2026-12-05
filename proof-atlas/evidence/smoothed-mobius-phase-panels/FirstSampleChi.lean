import FirstSampleEndpoint
import Zeta.Analysis.SpecialFunctions.GammaFactor
import Zeta.Gamma.Growth
import Zeta.Gamma.TrigammaDecay

/-! An unconditional bound for the functional-equation factor at the first sample. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSampleChi

open scoped Real
open Complex Set Zeta.RiemannSiegel
open FirstSampleContour FirstSampleEndpoint

private def gammaLine (x : ℝ) : ℂ := (x : ℂ) + ((sampleHeight / 2 : ℝ) : ℂ) * I

private theorem height_half_lower : (10^12 : ℝ) ≤ sampleHeight / 2 := by
  norm_num [sampleHeight]

private theorem gammaLine_re (x : ℝ) : (gammaLine x).re = x := by simp [gammaLine]

private theorem gammaLine_im (x : ℝ) : (gammaLine x).im = sampleHeight / 2 := by simp [gammaLine]

private theorem gammaLine_digamma_bound {x : ℝ} (hx : x ∈ Icc (61 / 100 : ℝ) (89 / 100)) :
    ‖Complex.digamma (gammaLine x)‖ ≤ 48 := by
  have hre : 0 < (gammaLine x).re := by rw [gammaLine_re]; linarith [hx.1]
  have him : sampleHeight / 2 ≤ ‖gammaLine x‖ := by
    have h := Complex.abs_im_le_norm (gammaLine x)
    rwa [gammaLine_im, abs_of_nonneg (by linarith [height_half_lower])] at h
  have h1 : 1 ≤ ‖gammaLine x‖ := by linarith [height_half_lower]
  have hcap : ‖gammaLine x‖ ≤ 2 * 10^12 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [gammaLine_re, gammaLine_im, abs_of_pos (by linarith [hx.1] : 0 < x),
      abs_of_nonneg (by linarith [height_half_lower])]
    norm_num [sampleHeight]
    linarith [hx.2]
  have hexp : (2 : ℝ)^41 ≤ Real.exp 41 := by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 41
  have hlog : Real.log ‖gammaLine x‖ ≤ 41 :=
    (Real.log_le_iff_le_exp (by linarith)).2 (hcap.trans ((by norm_num : (2 : ℝ) * 10^12 ≤ 2^41).trans hexp))
  exact (Complex.norm_digamma_le hre h1).trans (by linarith [Real.pi_lt_d6])

private theorem gamma_horizontal_log_bound :
    Real.log ‖Gamma (gammaLine (89 / 100))‖ -
      Real.log ‖Gamma (gammaLine (61 / 100))‖ ≤ 14 := by
  let region := Icc (61 / 100 : ℝ) (89 / 100)
  let f := fun x : ℝ => Real.log ‖Gamma (gammaLine x)‖
  have hder (x : ℝ) (hx : x ∈ region) :
      HasDerivWithinAt f (Complex.digamma (gammaLine x)).re region x := by
    have hp : HasDerivAt gammaLine (1 : ℂ) x := by
      change HasDerivAt (fun x : ℝ => (x : ℂ) + ((sampleHeight / 2 : ℝ) : ℂ) * I) 1 x
      exact (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
    have hre : 0 < (gammaLine x).re := by rw [gammaLine_re]; linarith [hx.1]
    simpa [f] using (Complex.hasDerivAt_log_norm_Gamma_comp hp hre).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ region) : ‖(Complex.digamma (gammaLine x)).re‖ ≤ 48 := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (gammaLine_digamma_bound hx)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
    (convex_Icc _ _) (show (61 / 100 : ℝ) ∈ region by norm_num [region])
      (show (89 / 100 : ℝ) ∈ region by norm_num [region])
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  norm_num at h
  exact (le_abs_self _).trans (h.trans (by norm_num))

private theorem gamma_horizontal_ratio_bound :
    ‖Gamma (gammaLine (89 / 100))‖ / ‖Gamma (gammaLine (61 / 100))‖ ≤ (3 : ℝ)^14 := by
  have h89 : 0 < ‖Gamma (gammaLine (89 / 100))‖ :=
    norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by rw [gammaLine_re]; norm_num))
  have h61 : 0 < ‖Gamma (gammaLine (61 / 100))‖ :=
    norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by rw [gammaLine_re]; norm_num))
  have hlog := gamma_horizontal_log_bound
  rw [← Real.log_div h89.ne' h61.ne'] at hlog
  have hratio := (Real.log_le_iff_le_exp (div_pos h89 h61)).1 hlog
  exact hratio.trans (by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 14)

private theorem gamma_numerator_im :
    ((1 - directSample) / 2).im = -(sampleHeight / 2) := by
  norm_num [directSample, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.sub_im]
  ring

private theorem gamma_numerator_shift :
    ‖Gamma ((1 - directSample) / 2)‖ =
      ‖Gamma (gammaLine (89 / 100))‖ / ‖(1 - directSample) / 2‖ := by
  let u : ℂ := (1 - directSample) / 2
  have huim : u.im = -(sampleHeight / 2) := gamma_numerator_im
  have hne : u ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at huim
    linarith [height_half_lower]
  have huconj : starRingEnd ℂ (u + 1) = gammaLine (89 / 100) := by
    apply Complex.ext
    · norm_num [u, gammaLine, directSample, Complex.div_re, Complex.normSq_apply,
        Complex.sub_re, Complex.add_re]
    · rw [gammaLine_im, Complex.conj_im, Complex.add_im, Complex.one_im, add_zero, huim, neg_neg]
  change ‖Gamma u‖ = ‖Gamma (gammaLine (89 / 100))‖ / ‖u‖
  apply (eq_div_iff (norm_ne_zero_iff.mpr hne)).2
  rw [← huconj, Gamma_conj, Complex.norm_conj, Gamma_add_one u hne, norm_mul, mul_comm]

private theorem gamma_numerator_height :
    (10^12 : ℝ) ≤ ‖(1 - directSample) / 2‖ := by
  have h := Complex.abs_im_le_norm ((1 - directSample) / 2)
  rw [gamma_numerator_im, abs_neg, abs_of_nonneg (by linarith [height_half_lower])] at h
  exact height_half_lower.trans h

private theorem gamma_denominator_eq : directSample / 2 = gammaLine (61 / 100) := by
  apply Complex.ext
  · norm_num [gammaLine, directSample, Complex.div_re, Complex.normSq_apply]
  · rw [gammaLine_im]
    norm_num [directSample, Complex.div_im, Complex.normSq_apply]

/-- The Gamma recurrence followed by a short horizontal digamma estimate gives ample slack. -/
theorem first_sample_chi_norm_le_one : ‖chi directSample‖ ≤ 1 := by
  have hp : ‖(π : ℂ) ^ (directSample - 1 / 2)‖ ≤ 4 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre : (directSample - 1 / 2).re = 18 / 25 := by
      norm_num [directSample, Complex.sub_re, Complex.div_re, Complex.normSq_apply]
    rw [hre]
    calc
      _ ≤ π ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by norm_num)
      _ ≤ _ := by rw [Real.rpow_one]; linarith [Real.pi_lt_d6]
  rw [chi_eq_cpow_mul_Gamma_div_Gamma, norm_div, norm_mul, gamma_numerator_shift, gamma_denominator_eq]
  calc
    _ = ‖(π : ℂ) ^ (directSample - 1 / 2)‖ *
        (‖Gamma (gammaLine (89 / 100))‖ / ‖Gamma (gammaLine (61 / 100))‖) /
          ‖(1 - directSample) / 2‖ := by simp only [div_eq_mul_inv]; ring
    _ ≤ (4 * 3^14 : ℝ) / 10^12 := by
      apply div_le_div₀ (by positivity) _ (by norm_num) gamma_numerator_height
      exact mul_le_mul hp gamma_horizontal_ratio_bound (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

theorem first_sample_chi_norm_bound : ‖chi directSample‖ ≤ 250000 :=
  first_sample_chi_norm_le_one.trans (by norm_num)

def gridCorrection : ℂ :=
  -contourGrid directSample - chi directSample * star (contourGrid reflectedSample)

theorem first_sample_weighted_contour_error :
    ‖(1 - (3 : ℂ) ^ (-directSample)) *
      ((-contourIntegral directSample crossing -
        chi directSample * star (contourIntegral reflectedSample crossing)) -
        gridCorrection)‖ ≤ (32 / 10^18 : ℝ) := by
  have hp : ‖(3 : ℂ) ^ (-directSample)‖ ≤ 1 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [directSample])
  have he : ‖1 - (3 : ℂ) ^ (-directSample)‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) ((3 : ℂ) ^ (-directSample))
    norm_num only [norm_one] at h
    linarith
  have hgrid := first_sample_combined_grid_error (chi directSample)
  have hgrid' : ‖(-contourIntegral directSample crossing -
    chi directSample * star (contourIntegral reflectedSample crossing)) - gridCorrection‖ ≤
      (16 / 10^18 : ℝ) := by
    dsimp only [gridCorrection]
    linarith [first_sample_chi_norm_le_one]
  rw [norm_mul]
  calc
    _ ≤ (2 : ℝ) * (16 / 10^18) := mul_le_mul he hgrid' (norm_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

end FVLT.PhaseAwarePanels.FirstSampleChi
