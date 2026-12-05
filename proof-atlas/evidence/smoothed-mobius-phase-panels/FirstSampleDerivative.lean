import FirstSampleDisk
import FirstSampleQuadrature
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-! The actual first-sample 48th derivatives and their Euler–Maclaurin remainder. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSampleDerivative

open scoped Nat Real Topology
open Complex Metric MeasureTheory Set Zeta.RiemannSiegel
open FirstSampleContour FirstSampleDisk FirstSampleQuadrature

def scaledComplex (s : ℂ) (w : ℂ) : ℂ := integrand s (diskLine (w / 128))

def scaledContour (s : ℂ) (x : ℝ) : ℂ := contourIntegrand s crossing (x / 128)

theorem scaledComplex_ofReal (s : ℂ) (x : ℝ) : scaledComplex s (x : ℂ) = scaledContour s x := by
  rw [scaledComplex, scaledContour, contourIntegrand, ← Complex.ofReal_ofNat (n := 128),
    ← Complex.ofReal_div, diskLine_ofReal]

private theorem unscaled_integrand_analyticAt_real (s : ℂ) (x : ℝ) :
    AnalyticAt ℂ (fun w : ℂ => integrand s (diskLine w)) (x : ℂ) := by
  have hrot : AnalyticAt ℂ
      (fun w : ℂ => exp ((π / 4 : ℝ) * I) * diskLine w) (x : ℂ) := by
    unfold diskLine
    fun_prop
  have hslit : exp ((π / 4 : ℝ) * I) * diskLine (x : ℂ) ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.2
    left
    rw [diskLine_ofReal, re_exp_pi_div_four_mul_I_mul_line]
    exact div_pos (by norm_num [crossing]) (by positivity)
  have hpow := hrot.cpow (analyticAt_const (v := -s)) hslit
  have hsin : Complex.sin ((π : ℂ) * diskLine (x : ℂ)) ≠ 0 := by
    rw [diskLine_ofReal]
    exact sin_pi_mul_line_ne_zero (n := (691008 : ℤ)) (by norm_num [crossing]) x
  simp only [integrand, slantCpow, kernel_eq_div_two_mul_I_mul_sin]
  apply (analyticAt_const.mul hpow).mul
  apply AnalyticAt.div (by unfold diskLine; fun_prop) (by unfold diskLine; fun_prop)
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsin

private theorem scaledComplex_analyticAt_real (s : ℂ) (x : ℝ) :
    AnalyticAt ℂ (scaledComplex s) (x : ℂ) := by
  have ha := unscaled_integrand_analyticAt_real s (x / 128)
  rw [Complex.ofReal_div, Complex.ofReal_ofNat] at ha
  exact ha.comp (f := fun w : ℂ => w / 128) (by fun_prop)

private theorem scaledComplex_iterated_analyticAt_real (s : ℂ) (n : ℕ) (x : ℝ) :
    AnalyticAt ℂ (iteratedDeriv n (scaledComplex s)) (x : ℂ) := by
  simpa only [iteratedDeriv_eq_iterate] using (scaledComplex_analyticAt_real s x).iterated_deriv n

theorem scaledContour_iteratedDeriv (s : ℂ) (n : ℕ) :
    iteratedDeriv n (scaledContour s) =
      fun x : ℝ => iteratedDeriv n (scaledComplex s) (x : ℂ) := by
  induction n with
  | zero =>
      funext x
      simpa only [iteratedDeriv_zero] using (scaledComplex_ofReal s x).symm
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      rw [iteratedDeriv_succ]
      exact ((scaledComplex_iterated_analyticAt_real s n x).differentiableAt.hasDerivAt.comp_ofReal).deriv

theorem scaledContour_hasDerivAt (s : ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n (scaledContour s))
      (iteratedDeriv (n + 1) (scaledContour s) x) x := by
  rw [scaledContour_iteratedDeriv s n, scaledContour_iteratedDeriv s (n + 1),
    iteratedDeriv_succ]
  exact (scaledComplex_iterated_analyticAt_real s n x).differentiableAt.hasDerivAt.comp_ofReal

private theorem scale_disk {x : ℝ} {w : ℂ} (hw : w ∈ closedBall (x : ℂ) 16) :
    ‖w / 128 - ((x / 128 : ℝ) : ℂ)‖ ≤ 1 / 8 := by
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, ← sub_div, norm_div, Complex.norm_ofNat]
  rw [mem_closedBall, dist_eq_norm] at hw
  linarith

private theorem scaledComplex_analyticAt_disk {s : ℂ} {x : ℝ} (hx : |x| ≤ 768)
    {w : ℂ} (hw : w ∈ closedBall (x : ℂ) 16) : AnalyticAt ℂ (scaledComplex s) w := by
  have hx' : |x / 128| ≤ 6 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]; linarith
  have hdist := scale_disk hw
  have hre := diskLine_re_pos hx' hdist
  have hsin := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (disk_sine_lower hdist))
  have hcont : Continuous (fun u : ℂ => (diskLine u).re) := by unfold diskLine; fun_prop
  have he : (principalIntegrand s) =ᶠ[𝓝 (w / 128)]
      (fun u : ℂ => integrand s (diskLine u)) := by
    filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt hre] with v hv
    exact (integrand_eq_principal s hv).symm
  have ha := (principal_integrand_analyticAt s hre hsin).congr he
  exact ha.comp (f := fun u : ℂ => u / 128) (by fun_prop)

/-- Cauchy's estimate for the scaled contour integrand, transferred to the real mesh. -/
theorem sample_scaled_cauchy {s : ℂ} {x C : ℝ} (hx : |x| ≤ 768) (n : ℕ)
    (hbound : ∀ w : ℂ, ‖w - ((x / 128 : ℝ) : ℂ)‖ ≤ 1 / 8 →
      ‖principalIntegrand s w‖ ≤ C) :
    ‖iteratedDeriv n (scaledContour s) x‖ ≤ C * (n ! : ℝ) / 16^n := by
  have hd : DifferentiableOn ℂ (scaledComplex s) (closedBall (x : ℂ) 16) :=
    fun w hw => (scaledComplex_analyticAt_disk hx hw).differentiableAt.differentiableWithinAt
  have ha := hd.diffContOnCl_ball (Subset.rfl : closedBall (x : ℂ) 16 ⊆ _)
  have hb (w : ℂ) (hw : w ∈ sphere (x : ℂ) 16) : ‖scaledComplex s w‖ ≤ C := by
    have hd' := scale_disk (sphere_subset_closedBall hw)
    have hx' : |x / 128| ≤ 6 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
      linarith
    rw [scaledComplex, integrand_eq_principal s (diskLine_re_pos hx' hd')]
    exact hbound _ hd'
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0 : ℝ) < 16) ha hb
  rw [scaledContour_iteratedDeriv]
  simpa only [mul_comm ((n ! : ℕ) : ℝ) C] using h

theorem sample_scaled_order48 {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) (hs : |s.re| ≤ 2) {x : ℝ} (hx : |x| ≤ 768) :
    ‖iteratedDeriv 48 (scaledContour s) x‖ ≤ (10^15 : ℝ) * (48 ! : ℝ) / 16^48 := by
  apply sample_scaled_cauchy hx
  have hx' : |x / 128| ≤ 6 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    linarith
  exact fun _ hw => principal_integrand_disk_bound ht hσ hs hx' hw

theorem first_sample_both_order48 :
    ∀ x ∈ uIcc (-768 : ℝ) 768,
      ‖iteratedDeriv 48 (scaledContour directSample) x‖ ≤ (10^15 : ℝ) * (48 ! : ℝ) / 16^48 ∧
      ‖iteratedDeriv 48 (scaledContour reflectedSample) x‖ ≤ (10^15 : ℝ) * (48 ! : ℝ) / 16^48 := by
  intro x hx
  rw [uIcc_of_le (by norm_num : (-768 : ℝ) ≤ 768)] at hx
  have ha : |x| ≤ 768 := abs_le.mpr hx
  exact ⟨sample_scaled_order48 (s := directSample) rfl (by norm_num [directSample])
      (by norm_num [directSample]) ha,
    sample_scaled_order48 (s := reflectedSample) rfl (by norm_num [reflectedSample])
      (by norm_num [reflectedSample]) ha⟩

theorem first_sample_both_integral_remainders :
    (1 / 128 : ℝ) * ‖eulerMaclaurinRemainder 48 (scaledContour directSample) (-768) 768‖
        < 43 / 10^19 ∧
    (1 / 128 : ℝ) * ‖eulerMaclaurinRemainder 48 (scaledContour reflectedSample) (-768) 768‖
        < 43 / 10^19 :=
  ⟨scaled_grid_integral_remainder _ (fun x hx => (first_sample_both_order48 x hx).1),
   scaled_grid_integral_remainder _ (fun x hx => (first_sample_both_order48 x hx).2)⟩

def endpointCorrection (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Ico 1 25, ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) •
    (iteratedDeriv (2 * k - 1) (scaledContour s) 768 -
      iteratedDeriv (2 * k - 1) (scaledContour s) (-768))

theorem exact_first_sample_grid (s : ℂ) :
    ∑ n ∈ Finset.range 1537, scaledContour s ((-768 : ℝ) + n)
      = (∫ x in (-768 : ℝ)..768, scaledContour s x)
        + (2⁻¹ : ℝ) • (scaledContour s (-768) + scaledContour s 768)
        + endpointCorrection s
        + eulerMaclaurinRemainder 48 (scaledContour s) (-768) 768 := by
  have hc (q : ℕ) : Continuous (iteratedDeriv q (scaledContour s)) :=
    continuous_iff_continuousAt.2 fun x => (scaledContour_hasDerivAt s q x).continuousAt
  have h := eulerMaclaurin_sum_eq (f := scaledContour s) (-768) (N := 1536) (p := 48)
    (by norm_num) (fun q _ x _ => scaledContour_hasDerivAt s q x)
    (fun q _ _ => (hc q).intervalIntegrable _ _)
  convert h using 1 <;> norm_num [endpointCorrection]

end FVLT.PhaseAwarePanels.FirstSampleDerivative
