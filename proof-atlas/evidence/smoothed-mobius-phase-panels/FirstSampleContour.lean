import Zeta.RiemannSiegel.Phase
import Zeta.RiemannSiegel.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The real tails of both shifted contours for the first FVLT sample. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSampleContour

open scoped Real
open Complex MeasureTheory Set Zeta.RiemannSiegel

def crossing : ℝ := 1382017 / 2
def sampleHeight : ℝ := 12000701331193 / 4

private theorem crossing_pos : 0 < crossing := by norm_num [crossing]
private theorem sampleHeight_nonneg : 0 ≤ sampleHeight := by norm_num [sampleHeight]

theorem crossing_phase_coefficient :
    2 * π * |sampleHeight / (2 * π) - crossing ^ 2| / crossing ≤ 2 := by
  have hpi : 0 < 2 * π := by positivity
  have hc : 0 < crossing := crossing_pos
  have h :
      |sampleHeight - (2 * π) * crossing ^ 2| ≤ 2 * crossing := by
    rw [abs_le]
    constructor <;> norm_num [sampleHeight, crossing] <;>
      linarith [Real.pi_gt_d6, Real.pi_lt_d6]
  rw [show sampleHeight / (2 * π) - crossing ^ 2 =
    (sampleHeight - (2 * π) * crossing ^ 2) / (2 * π) by field_simp,
    abs_div, abs_of_pos hpi, mul_div_cancel₀ _ hpi.ne', div_le_iff₀ hc]
  exact h

theorem sample_phase_le (w : ℝ) :
    phase sampleHeight crossing w ≤ -(3 * |w| ^ 2) + 2 * |w| := by
  have hT : sampleHeight / (2 * π) ≤ 2 * crossing ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    norm_num [sampleHeight, crossing]
    linarith [Real.pi_gt_d6]
  calc
    _ ≤ -(π * w ^ 2) + (2 * π * |sampleHeight / (2 * π) - crossing ^ 2| / crossing) * |w| :=
      phase_le sampleHeight_nonneg crossing_pos hT w
    _ ≤ -(3 * |w| ^ 2) + 2 * |w| := by
      rw [sq_abs]
      have hpi : (3 : ℝ) ≤ π := by linarith [Real.pi_gt_d6]
      gcongr
      exact crossing_phase_coefficient

private theorem one_le_line_norm (w : ℝ) : 1 ≤ ‖line crossing w‖ := by
  apply le_trans _ (norm_line_ge crossing w)
  rw [le_div_iff₀ (by positivity)]
  have h : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  norm_num [crossing]
  linarith

private theorem phase_norm_identity (s : ℂ) (w : ℝ) (ht : s.im = sampleHeight) :
    ‖contourIntegrand s crossing w‖ =
      ‖line crossing w‖ ^ (-s.re) * Real.exp (phase sampleHeight crossing w) /
      (2 * ‖Complex.sin (π * line crossing w)‖) := by
  have hnorm : 0 < ‖line crossing w‖ := lt_of_lt_of_le zero_lt_one (one_le_line_norm w)
  rw [norm_contourIntegrand_eq_exp s crossing_pos, Real.rpow_def_of_pos hnorm,
    ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, Complex.neg_re, ht, phase]
  congr 2
  ring

private theorem sine_lower (w : ℝ) : 1 ≤ 2 * ‖Complex.sin (π * line crossing w)‖ := by
  have h := norm_sin_pi_mul_line_ge (n := (691008 : ℤ))
    (show crossing = (691008 : ℤ) + 1 / 2 by norm_num [crossing]) w
  have hs : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

theorem sample_contour_integrand_tail (s : ℂ) (ht : s.im = sampleHeight)
    (hσ : -1 ≤ s.re) {w : ℝ} (hw : 6 ≤ |w|) :
    ‖contourIntegrand s crossing w‖ ≤
      ((1 : ℝ) / 10^19) * Real.exp (-(1 / 6 : ℝ) * w ^ 2) := by
  have hu : 0 ≤ |w| := abs_nonneg _
  have hpow : ‖line crossing w‖ ^ (-s.re) ≤ ‖line crossing w‖ := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (one_le_line_norm w)
      (show -s.re ≤ 1 by linarith))
  have ha : ‖line crossing w‖ ≤ (10^6 : ℝ) * Real.exp |w| := by
    calc
      _ ≤ crossing + 2 * |w| := norm_line_le crossing_pos.le w
      _ ≤ (10^6 : ℝ) * (1 + |w|) := by norm_num [crossing]; linarith
      _ ≤ _ := by
        gcongr
        simpa [add_comm] using Real.add_one_le_exp |w|
  have hph : |w| + phase sampleHeight crossing w ≤ -84 - (1 / 6 : ℝ) * w ^ 2 := by
    have hquadratic : (6 : ℝ) * (|w| - 6) ≤ |w| * (|w| - 6) :=
      mul_le_mul_of_nonneg_right hw (by linarith)
    have hs := sample_phase_le w
    rw [← sq_abs w]
    nlinarith
  have hconst : (10^6 : ℝ) * Real.exp (-84) ≤ 1 / 10^19 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      convert Real.add_one_le_exp (1 : ℝ) using 1
      norm_num
    have hp : (2 : ℝ)^84 ≤ Real.exp 84 := by
      simpa [← Real.exp_nat_mul] using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he 84)
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ (1 / 10^19 : ℝ) * 2^84 := by norm_num
      _ ≤ _ := by gcongr
  rw [phase_norm_identity s w ht]
  calc
    _ ≤ ‖line crossing w‖ ^ (-s.re) * Real.exp (phase sampleHeight crossing w) :=
      div_le_self (by positivity) (sine_lower w)
    _ ≤ ((10^6 : ℝ) * Real.exp |w|) * Real.exp (phase sampleHeight crossing w) :=
      mul_le_mul_of_nonneg_right (hpow.trans ha) (Real.exp_nonneg _)
    _ ≤ (10^6 : ℝ) * Real.exp (-84 - (1 / 6 : ℝ) * w ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hph) (by norm_num)
    _ ≤ _ := by
      rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
      rw [show -((1 / 6 : ℝ) * w ^ 2) = -(1 / 6 : ℝ) * w ^ 2 by ring]
      gcongr

def truncatedContour (s : ℂ) : ℂ :=
  (1 + I) * ∫ w in Icc (-6 : ℝ) 6, contourIntegrand s crossing w

theorem sample_contour_truncation (s : ℂ) (ht : s.im = sampleHeight) (hσ : -1 ≤ s.re) :
    ‖contourIntegral s crossing - truncatedContour s‖ ≤ (1 / 10^18 : ℝ) := by
  let region := Icc (-6 : ℝ) 6
  let f := contourIntegrand s crossing
  let majorant := fun w : ℝ => ((1 : ℝ) / 10^19) * Real.exp (-(1 / 6 : ℝ) * w ^ 2)
  have hm : MeasurableSet region := measurableSet_Icc
  have hf : Integrable f :=
    integrable_contourIntegrand s crossing_pos (c := 1 / 2) (by norm_num)
      fun w => by linarith [sine_lower w]
  have hg : Integrable majorant := by
    dsimp [majorant]
    simpa only [neg_mul] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)).const_mul (1 / 10^19 : ℝ)
  have hb : ‖∫ w in regionᶜ, f w‖ ≤ ∫ w in regionᶜ, majorant w := by
    refine norm_integral_le_of_norm_le hg.integrableOn ?_
    filter_upwards [ae_restrict_mem hm.compl] with w hw
    apply sample_contour_integrand_tail s ht hσ
    simp only [region, mem_compl_iff, mem_Icc, not_and_or, not_le] at hw
    rw [le_abs]
    exact hw.symm.imp le_of_lt (by intro h; linarith)
  have hnonneg (w : ℝ) : 0 ≤ majorant w := by dsimp [majorant]; positivity
  have hh : (∫ w in regionᶜ, majorant w) ≤ ∫ w, majorant w :=
    setIntegral_le_integral hg (Filter.Eventually.of_forall hnonneg)
  have hgValue : (∫ w, majorant w) ≤ (5 / 10^19 : ℝ) := by
    dsimp [majorant]
    rw [integral_const_mul, integral_gaussian]
    have hs : Real.sqrt (π / (1 / 6)) ≤ 5 := by
      apply (Real.sqrt_le_left (by norm_num)).2
      norm_num
      linarith [Real.pi_lt_d6]
    linarith
  have hspeed : ‖(1 : ℂ) + I‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) I
    norm_num only [norm_one, Complex.norm_I, one_add_one_eq_two] at h
    exact h
  change ‖(1 + I) * (∫ w, f w) - (1 + I) * (∫ w in region, f w)‖ ≤ _
  rw [← mul_sub, ← integral_add_compl hm hf, add_sub_cancel_left, norm_mul]
  calc
    _ ≤ 2 * (5 / 10^19 : ℝ) :=
      mul_le_mul hspeed (hb.trans (hh.trans hgValue)) (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

def directSample : ℂ := ⟨61 / 50, sampleHeight⟩

def reflectedSample : ℂ := ⟨-11 / 50, sampleHeight⟩

theorem first_sample_both_truncations :
    ‖contourIntegral directSample crossing - truncatedContour directSample‖ ≤ (1 / 10^18 : ℝ) ∧
    ‖contourIntegral reflectedSample crossing - truncatedContour reflectedSample‖ ≤ (1 / 10^18 : ℝ) :=
  ⟨sample_contour_truncation directSample rfl (by norm_num [directSample]),
   sample_contour_truncation reflectedSample rfl (by norm_num [reflectedSample])⟩

theorem first_sample_combined_truncation (multiplier : ℂ) :
    ‖(-contourIntegral directSample crossing -
        multiplier * star (contourIntegral reflectedSample crossing)) -
      (-truncatedContour directSample - multiplier * star (truncatedContour reflectedSample))‖
      ≤ (1 / 10^18 : ℝ) * (1 + ‖multiplier‖) := by
  obtain ⟨hd, hr⟩ := first_sample_both_truncations
  calc
    _ = ‖(contourIntegral directSample crossing - truncatedContour directSample) +
         multiplier * star (contourIntegral reflectedSample crossing -
           truncatedContour reflectedSample)‖ := by
      rw [← norm_neg]
      congr 1
      rw [star_sub]
      ring
    _ ≤ ‖contourIntegral directSample crossing - truncatedContour directSample‖ +
        ‖multiplier‖ * ‖contourIntegral reflectedSample crossing -
          truncatedContour reflectedSample‖ := by
      simpa only [norm_mul, norm_star] using
        norm_add_le (contourIntegral directSample crossing - truncatedContour directSample)
          (multiplier * star (contourIntegral reflectedSample crossing -
            truncatedContour reflectedSample))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg multiplier)]

end FVLT.PhaseAwarePanels.FirstSampleContour
