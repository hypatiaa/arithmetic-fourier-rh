import FirstSampleGridAssembly

/-! The two outer portions of the quadrature are smaller than the finite-grid budget. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample.Grid

open scoped Real
open Complex Set Zeta.RiemannSiegel FirstSampleContour FirstSampleDerivative FirstSampleDisk

private theorem contour_integrand_center_bound_of_phase {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) {x R : ℝ} (hx : |x| ≤ 6)
    (hph : Zeta.RiemannSiegel.phase sampleHeight crossing x ≤ R) :
    ‖contourIntegrand s crossing x‖ ≤ 64 * Real.exp R := by
  have ha : 0 < crossing := by norm_num [crossing]
  have hnorm : 1 ≤ ‖line crossing x‖ := by
    apply le_trans _ (norm_line_ge crossing x)
    rw [le_div_iff₀ (by positivity)]
    have h : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    norm_num [crossing]
    linarith
  have hamp : ‖line crossing x‖ ^ (-s.re) ≤ 32 := by
    calc
      _ ≤ ‖line crossing x‖ ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnorm (by linarith)
      _ ≤ (32 ^ (4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
        have h := norm_line_le ha.le x
        norm_num [crossing] at h ⊢
        linarith
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
        norm_num
  have hform : ‖contourIntegrand s crossing x‖ =
      ‖line crossing x‖ ^ (-s.re) * Real.exp (Zeta.RiemannSiegel.phase sampleHeight crossing x) /
      (2 * ‖Complex.sin (π * line crossing x)‖) := by
    rw [norm_contourIntegrand_eq_exp s ha,
      Real.rpow_def_of_pos (zero_lt_one.trans_le hnorm),
      ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, Complex.neg_re, ht, Zeta.RiemannSiegel.phase]
    congr 2
    ring
  have hd := disk_sine_lower (x := x) (w := (x : ℂ)) (by norm_num)
  rw [diskLine_ofReal] at hd
  rw [hform]
  calc
    _ ≤ (32 * Real.exp R) / (2 * (1 / 4 : ℝ)) := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul hamp (Real.exp_le_exp.2 hph) (Real.exp_nonneg _) (by norm_num))
        (by norm_num) (by linarith)
    _ = _ := by ring

theorem phase_outer_quadrature {w : ℝ} (hw : 2 ≤ |w|) (hu : |w| ≤ 6) :
    Zeta.RiemannSiegel.phase sampleHeight crossing w ≤ -44 := by
  have ha : 0 < crossing := by norm_num [crossing]
  have ht : 0 ≤ sampleHeight := by norm_num [sampleHeight]
  have hp : (25 / 4 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_d6]
  have hT : sampleHeight / (2 * π) ≤ 2 * crossing^2 := by
    rw [div_le_iff₀ (by positivity)]
    norm_num [sampleHeight, crossing]
    linarith [Real.pi_gt_d6]
  have hw' : -(crossing / 2) ≤ w := by
    have hu' := (abs_le.mp hu).1
    norm_num [crossing]
    linarith
  let gap := |sampleHeight / (2 * π) - crossing^2|
  have hgap0 : 0 ≤ gap := abs_nonneg _
  have hgap : gap ≤ crossing := by
    have h := crossing_phase_coefficient
    change 2 * π * gap / crossing ≤ 2 at h
    rw [div_le_iff₀ ha] at h
    nlinarith [mul_nonneg (show 0 ≤ 2 * π - 2 by linarith) hgap0]
  have hcoef : (99 / 100 : ℝ) ≤ 1 - gap / crossing^2 := by
    suffices gap / crossing^2 ≤ (1 / 100 : ℝ) by linarith
    rw [div_le_iff₀ (by positivity)]
    exact hgap.trans (by norm_num [crossing])
  have hratio : (99 / 100 : ℝ) ≤ crossing / (crossing + |w|) := by
    rw [le_div_iff₀ (by positivity)]
    norm_num [crossing]
    linarith
  have h1 : (6 : ℝ) * w^2 ≤ 2 * π * w^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h2 : (6 : ℝ) * w^2 ≤
      (1 - gap / crossing^2) * (2 * π * crossing * w^2 / (crossing + |w|)) := by
    calc
      _ ≤ ((99 / 100 : ℝ) * (99 / 100) * (25 / 4)) * w^2 := by
        gcongr
        norm_num
      _ ≤ ((1 - gap / crossing^2) * (crossing / (crossing + |w|)) * (2 * π)) * w^2 := by
        gcongr
      _ = _ := by ring
  have h3 : 2 * π * gap / crossing * |w| ≤ 2 * |w| :=
    mul_le_mul_of_nonneg_right crossing_phase_coefficient (abs_nonneg _)
  have hph := phase_le' ht ha hT hw'
  change Zeta.RiemannSiegel.phase sampleHeight crossing w ≤ -(2 * π * w^2) -
    (1 - gap / crossing^2) * (2 * π * crossing * w^2 / (crossing + |w|)) +
    2 * π * gap / crossing * |w| at hph
  have hquad : -(12 * w^2) + 2 * |w| ≤ -44 := by
    rw [← sq_abs w]
    nlinarith [mul_nonneg (show 0 ≤ |w|-2 by linarith) (show 0 ≤ 12*|w|+22 by linarith)]
  linarith

theorem gridRange_outer_bound {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) {a b : ℕ} (hb : b ≤ 1537)
    (ho : ∀ i ∈ Finset.Ico a b, i ≤ 512 ∨ 1024 ≤ i) :
    ‖gridRange s.re a b‖ ≤ ((b-a : ℕ) : ℝ) * (1 / 10^17 : ℝ) := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he44 : (27 / 10 : ℝ)^44 ≤ Real.exp 44 := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27/10) he 44
  have hnode (i : ℕ) (hi : i ∈ Finset.Ico a b) : ‖gridRow s.re i‖ ≤ (1 / 10^17 : ℝ) := by
    have him := Finset.mem_Ico.mp hi
    have hi' : i < 1537 := him.2.trans_le hb
    have hin : (i : ℝ) ≤ 1536 := by exact_mod_cast (Nat.le_of_lt_succ hi')
    let w : ℝ := ((-768 : ℝ) + i)/128
    have hu : |w| ≤ 6 := by
      unfold w
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    have hw : 2 ≤ |w| := by
      rcases ho i hi with h | h
      · have h' : (i : ℝ) ≤ 512 := by exact_mod_cast h
        exact (show (2 : ℝ) ≤ -w by dsimp [w]; linarith).trans (neg_le_abs _)
      · have h' : (1024 : ℝ) ≤ i := by exact_mod_cast h
        exact (show (2 : ℝ) ≤ w by dsimp [w]; linarith).trans (le_abs_self _)
    rw [gridRow_eq_scaledContour ht hi', scaledContour]
    change ‖contourIntegrand s crossing w‖ ≤ _
    have hph := phase_outer_quadrature hw hu
    calc
      _ ≤ 64 * Real.exp (-44) := contour_integrand_center_bound_of_phase ht hσ hu hph
      _ = 64 * (Real.exp 44)⁻¹ := by rw [Real.exp_neg]
      _ ≤ 64 * ((27 / 10 : ℝ)^44)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) he44) (by norm_num)
      _ ≤ _ := by norm_num
  unfold gridRange
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hnode).trans_eq ?_)
  simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

end FVLT.PhaseAwarePanels.FirstSample.Grid
