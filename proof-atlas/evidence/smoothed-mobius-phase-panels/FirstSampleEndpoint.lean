import FirstSampleDerivative

/-! The Bernoulli endpoint corrections on the actual 1,537-node grid. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSampleEndpoint

open scoped Nat Real
open Complex MeasureTheory Set Zeta.RiemannSiegel
open FirstSampleContour FirstSampleDisk FirstSampleDerivative FirstSampleQuadrature

private def edgeCap : ℝ := 1 / (2 : ℝ)^71

private theorem edgeCap_nonneg : 0 ≤ edgeCap := by norm_num [edgeCap]

private theorem endpoint_derivative_bound {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) (hs : |s.re| ≤ 2)
    {x : ℝ} (hx : |x| = 768) (n : ℕ) :
    ‖iteratedDeriv n (scaledContour s) x‖ ≤ edgeCap * (n ! : ℝ) / 16^n := by
  apply sample_scaled_cauchy hx.le
  have hp : |x / 128| = 6 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), hx]; norm_num
  exact fun _ hw => principal_integrand_endpoint_disk_bound ht hσ hs hp hw

private theorem bernoulli_coefficient_norm {k : ℕ} (hk : 1 ≤ k) :
    ‖((bernoulli k : ℝ) / (k ! : ℝ))‖ ≤ 4 / 6^k := by
  have hB := Complex.Stirling.abs_bernoulliFun_le hk (x := 0) (by simp)
  rw [bernoulliFun_eval_zero] at hB
  have hd : (6 : ℝ)^k ≤ (2 * π)^k :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) k
  have hF : 0 < (k ! : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hF]
  calc
    _ ≤ (4 * (k ! : ℝ) / (2 * π)^k) / (k ! : ℝ) :=
      div_le_div_of_nonneg_right hB hF.le
    _ = 4 / (2 * π)^k := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hd

private theorem endpoint_term_norm {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) (hs : |s.re| ≤ 2)
    {k : ℕ} (hk : k ∈ Finset.Ico 1 25) :
    ‖((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) •
      (iteratedDeriv (2 * k - 1) (scaledContour s) 768 -
        iteratedDeriv (2 * k - 1) (scaledContour s) (-768))‖ ≤ (8 / 6 : ℝ) * edgeCap := by
  let j := 2 * k - 1
  have hk' := Finset.mem_Ico.mp hk
  have hj : j + 1 = 2 * k := by dsimp [j]; omega
  have hjmax : j ≤ 47 := by dsimp [j]; omega
  have hfac : (j ! : ℝ) ≤ 96^j := by
    exact_mod_cast (Nat.factorial_le_pow j).trans
      (Nat.pow_le_pow_left (show j ≤ 96 by omega) j)
  have hratio : (j ! : ℝ) / 96^j ≤ 1 := (div_le_one (by positivity)).2 hfac
  have hp := endpoint_derivative_bound ht hσ hs (x := 768) (by norm_num) j
  have hm := endpoint_derivative_bound ht hσ hs (x := -768) (by norm_num) j
  have hdiff : ‖iteratedDeriv j (scaledContour s) 768 - iteratedDeriv j (scaledContour s) (-768)‖ ≤
      2 * (edgeCap * (j ! : ℝ) / 16^j) := by
    linarith [norm_sub_le (iteratedDeriv j (scaledContour s) 768)
      (iteratedDeriv j (scaledContour s) (-768))]
  change ‖((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) •
    (iteratedDeriv j (scaledContour s) 768 - iteratedDeriv j (scaledContour s) (-768))‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ (4 / (6 : ℝ)^(2 * k)) * (2 * (edgeCap * (j ! : ℝ) / 16^j)) :=
      mul_le_mul (bernoulli_coefficient_norm (by omega)) hdiff (norm_nonneg _) (by positivity)
    _ = ((8 / 6 : ℝ) * edgeCap) * ((j ! : ℝ) / 96^j) := by
      rw [← hj, pow_succ, show (96 : ℝ) = 6 * 16 by norm_num, mul_pow]
      field_simp
      ring
    _ ≤ _ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hratio (mul_nonneg (by norm_num) edgeCap_nonneg)

theorem sample_scaled_endpoint_correction {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) (hs : |s.re| ≤ 2) :
    (1 / 128 : ℝ) * ‖endpointCorrection s‖ ≤ 1 / (2 : ℝ)^73 := by
  unfold endpointCorrection
  have hsum := (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ hk => endpoint_term_norm ht hσ hs hk)
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  calc
    _ ≤ (1 / 128 : ℝ) * ((24 : ℝ) * ((8 / 6 : ℝ) * edgeCap)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hsum
    _ = _ := by norm_num [edgeCap]

theorem first_sample_both_endpoint_corrections :
    (1 / 128 : ℝ) * ‖endpointCorrection directSample‖ ≤ 1 / (2 : ℝ)^73 ∧
    (1 / 128 : ℝ) * ‖endpointCorrection reflectedSample‖ ≤ 1 / (2 : ℝ)^73 :=
  ⟨sample_scaled_endpoint_correction (s := directSample) rfl (by norm_num [directSample])
      (by norm_num [directSample]),
    sample_scaled_endpoint_correction (s := reflectedSample) rfl (by norm_num [reflectedSample])
      (by norm_num [reflectedSample])⟩

/-- The finite trapezoidal sum in the original contour coordinate, including its speed. -/
def contourGrid (s : ℂ) : ℂ :=
  (1 + I) * ((1 / 128 : ℝ) •
    ((∑ n ∈ Finset.range 1537, scaledContour s ((-768 : ℝ) + n)) -
      (2⁻¹ : ℝ) • (scaledContour s (-768) + scaledContour s 768)))

private theorem contourGrid_sub_truncated (s : ℂ) :
    contourGrid s - truncatedContour s =
      (1 + I) * ((1 / 128 : ℝ) •
        (endpointCorrection s + eulerMaclaurinRemainder 48 (scaledContour s) (-768) 768)) := by
  have hchange : (1 / 128 : ℝ) • (∫ x in (-768 : ℝ)..768, scaledContour s x) =
      ∫ x in Icc (-6 : ℝ) 6, contourIntegrand s crossing x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-6 : ℝ) ≤ 6)]
    simp only [one_div, scaledContour, intervalIntegral.inv_smul_integral_comp_div]
    norm_num
  rw [contourGrid, truncatedContour, ← hchange, ← mul_sub, ← smul_sub, exact_first_sample_grid]
  congr 2
  abel

theorem sample_contour_grid_error {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) (hs : |s.re| ≤ 2) :
    ‖contourIntegral s crossing - contourGrid s‖ < (8 / 10^18 : ℝ) := by
  have ht' := sample_contour_truncation s ht (by linarith)
  have he := sample_scaled_endpoint_correction ht hσ hs
  have hr := scaled_grid_integral_remainder (scaledContour s) (fun x hx => by
    apply sample_scaled_order48 ht hσ hs
    rw [uIcc_of_le (by norm_num : (-768 : ℝ) ≤ 768)] at hx
    exact abs_le.mpr hx)
  have hspeed : ‖(1 : ℂ) + I‖ ≤ 3 / 2 := by
    have h : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num [Complex.add_re, Complex.add_im]
    nlinarith [norm_nonneg ((1 : ℂ) + I)]
  have hgrid : ‖contourGrid s - truncatedContour s‖ ≤
      (3 / 2 : ℝ) * (1 / 2^73 + 43 / 10^19) := by
    rw [contourGrid_sub_truncated, norm_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 128)]
    refine mul_le_mul hspeed ?_ (by positivity) (by norm_num)
    have h := norm_add_le (endpointCorrection s)
      (eulerMaclaurinRemainder 48 (scaledContour s) (-768) 768)
    nlinarith
  calc
    _ = ‖(contourIntegral s crossing - truncatedContour s) -
        (contourGrid s - truncatedContour s)‖ := by congr 1; abel
    _ ≤ ‖contourIntegral s crossing - truncatedContour s‖ +
        ‖contourGrid s - truncatedContour s‖ := norm_sub_le _ _
    _ ≤ (1 / 10^18 : ℝ) + (3 / 2 : ℝ) * (1 / 2^73 + 43 / 10^19) := add_le_add ht' hgrid
    _ < _ := by norm_num

theorem first_sample_both_contour_grid_errors :
    ‖contourIntegral directSample crossing - contourGrid directSample‖ < (8 / 10^18 : ℝ) ∧
    ‖contourIntegral reflectedSample crossing - contourGrid reflectedSample‖ < (8 / 10^18 : ℝ) :=
  ⟨sample_contour_grid_error (s := directSample) rfl (by norm_num [directSample])
      (by norm_num [directSample]),
    sample_contour_grid_error (s := reflectedSample) rfl (by norm_num [reflectedSample])
      (by norm_num [reflectedSample])⟩

theorem first_sample_combined_grid_error (multiplier : ℂ) :
    ‖(-contourIntegral directSample crossing -
        multiplier * star (contourIntegral reflectedSample crossing)) -
      (-contourGrid directSample - multiplier * star (contourGrid reflectedSample))‖
      < (8 / 10^18 : ℝ) * (1 + ‖multiplier‖) := by
  obtain ⟨hd, hr⟩ := first_sample_both_contour_grid_errors
  calc
    _ = ‖(contourIntegral directSample crossing - contourGrid directSample) +
         multiplier * star (contourIntegral reflectedSample crossing -
           contourGrid reflectedSample)‖ := by
      rw [← norm_neg]
      congr 1
      rw [star_sub]
      ring
    _ ≤ ‖contourIntegral directSample crossing - contourGrid directSample‖ +
        ‖multiplier‖ * ‖contourIntegral reflectedSample crossing - contourGrid reflectedSample‖ := by
      simpa only [norm_mul, norm_star] using
        norm_add_le (contourIntegral directSample crossing - contourGrid directSample)
          (multiplier * star (contourIntegral reflectedSample crossing - contourGrid reflectedSample))
    _ < _ := by
      have hR := mul_le_mul_of_nonneg_left hr.le (norm_nonneg multiplier)
      linarith

end FVLT.PhaseAwarePanels.FirstSampleEndpoint
