import FirstSampleContour
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A pole-free disk and a modulus bound for the first-sample integrands. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSampleDisk

open scoped Real
open Complex Metric Zeta.RiemannSiegel FirstSampleContour

def diskLine (w : ℂ) : ℂ := (crossing : ℂ) + (1 + I) * w

def principalExponent (s w : ℂ) : ℂ :=
  -s * Complex.log (diskLine w) + (π : ℂ) * I * diskLine w ^ 2

def principalIntegrand (s w : ℂ) : ℂ :=
  Complex.exp (principalExponent s w) / (2 * I * Complex.sin ((π : ℂ) * diskLine w))

theorem diskLine_ofReal (x : ℝ) : diskLine (x : ℂ) = line crossing x := by
  rw [diskLine, line, Complex.ofReal_add]
  ring

private theorem speed_le : ‖(1 : ℂ) + I‖ ≤ 3 / 2 := by
  have h : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [Complex.add_re, Complex.add_im]
  nlinarith [norm_nonneg ((1 : ℂ) + I)]

private theorem norm_crossing : ‖(crossing : ℂ)‖ = crossing := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num [crossing])]

private theorem diskLine_displacement {x : ℝ} (hx : |x| ≤ 6) {w : ℂ}
    (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) : ‖diskLine w - (crossing : ℂ)‖ ≤ 10 := by
  have hnorm : ‖w‖ ≤ 49 / 8 := by
    have h := norm_add_le (w - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  rw [show diskLine w - (crossing : ℂ) = (1 + I) * w by unfold diskLine; ring, norm_mul]
  calc
    _ ≤ (3 / 2 : ℝ) * (49 / 8) :=
      mul_le_mul speed_le hnorm (norm_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

theorem diskLine_re_pos {x : ℝ} (hx : |x| ≤ 6) {w : ℂ}
    (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) : 0 < (diskLine w).re := by
  have h := (Complex.abs_re_le_norm _).trans (diskLine_displacement hx hw)
  rw [Complex.sub_re, Complex.ofReal_re] at h
  have h' := (abs_le.mp h).1
  norm_num [crossing] at h'
  linarith

private theorem diskLine_norm_lower {x : ℝ} (hx : |x| ≤ 6) {w : ℂ}
    (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) : crossing - 10 ≤ ‖diskLine w‖ := by
  have h := norm_add_le (-(diskLine w - (crossing : ℂ))) (diskLine w)
  rw [norm_neg, show -(diskLine w - (crossing : ℂ)) + diskLine w =
    (crossing : ℂ) by ring, norm_crossing] at h
  linarith [diskLine_displacement hx hw]

private theorem diskLine_sum_norm {x : ℝ} (hx : |x| ≤ 6) {w : ℂ}
    (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) : ‖diskLine w + (crossing : ℂ)‖ ≤ 2 * crossing + 10 := by
  have h := norm_add_le (diskLine w - (crossing : ℂ)) (2 * (crossing : ℂ))
  rw [show diskLine w - (crossing : ℂ) + 2 * crossing = diskLine w + crossing by ring,
    norm_mul, norm_crossing] at h
  norm_num at h
  linarith [diskLine_displacement hx hw]

private theorem abs_sin_re_le_norm_sin (z : ℂ) : |Real.sin z.re| ≤ ‖Complex.sin z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, Complex.norm_sin_sq]
  linarith [sq_nonneg (Real.sinh z.im)]

theorem disk_sine_lower {x : ℝ} {w : ℂ} (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) :
    (1 / 4 : ℝ) ≤ ‖Complex.sin ((π : ℂ) * diskLine w)‖ := by
  set z := diskLine w
  have him : |w.im| ≤ 1 / 8 := by
    have h := (Complex.abs_im_le_norm (w - (x : ℂ))).trans hw
    simpa using h
  rcases le_or_gt (1 / 8 : ℝ) |z.im| with hfar | hnear
  · have hsinh := Complex.sinh_abs_im_le_norm_sin ((π : ℂ) * z)
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
      abs_mul, abs_of_pos Real.pi_pos] at hsinh
    refine le_trans ?_ ((Real.self_le_sinh_iff.2 (by positivity)).trans hsinh)
    nlinarith [mul_le_mul_of_nonneg_left hfar Real.pi_pos.le, Real.pi_gt_three]
  · have heq : z.re - crossing = z.im - 2 * w.im := by
      dsimp [z, diskLine]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      ring
    have hδ : |z.re - crossing| ≤ 3 / 8 := by
      rw [heq, abs_le]
      obtain ⟨h₁, h₂⟩ := abs_le.mp him
      obtain ⟨h₃, h₄⟩ := abs_lt.mp hnear
      constructor <;> linarith
    have hs : Real.sin (π * z.re) = Real.cos (π * (z.re - crossing)) := by
      rw [show π * z.re = π * (z.re - crossing) + π / 2 + (691008 : ℤ) * π by
        norm_num [crossing]; ring, Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two]
      norm_num
    have hπ := Real.pi_pos
    have hab : |π * (z.re - crossing)| ≤ 3 * π / 8 := by
      rw [abs_mul, abs_of_pos hπ]
      nlinarith [mul_le_mul_of_nonneg_left hδ hπ.le]
    have hlow : (1 / 4 : ℝ) ≤ Real.cos (π * (z.re - crossing)) := by
      rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
      have hJ := Real.mul_le_sin (x := π / 2 - |π * (z.re - crossing)|)
        (by linarith) (by linarith [abs_nonneg (π * (z.re - crossing))])
      refine le_trans ?_ hJ
      rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
      linarith
    have hnorm := abs_sin_re_le_norm_sin ((π : ℂ) * z)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hs] at hnorm
    exact hlow.trans ((le_abs_self _).trans hnorm)

private theorem line_hasDerivAt (w : ℂ) : HasDerivAt diskLine (1 + I) w := by
  change HasDerivAt (fun z : ℂ => (crossing : ℂ) + (1 + I) * z) (1 + I) w
  simpa only [id_eq, mul_one] using
    ((hasDerivAt_id w).const_mul (1 + I)).const_add (crossing : ℂ)

def exponentDerivative (s w : ℂ) : ℂ :=
  (1 + I) * (2 * (π : ℂ) * I * diskLine w ^ 2 - s) / diskLine w

private theorem exponent_hasDerivAt {s w : ℂ} (hw : 0 < (diskLine w).re) :
    HasDerivAt (principalExponent s) (exponentDerivative s w) w := by
  have hz : diskLine w ∈ slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hw)
  have h := ((line_hasDerivAt w).clog hz).const_mul (-s) |>.add
    (((line_hasDerivAt w).pow 2).const_mul ((π : ℂ) * I))
  convert h using 1
  · rfl
  · unfold exponentDerivative
    have hne := Complex.ne_zero_of_re_pos hw
    field_simp
    ring

private theorem abs_height_gap : |sampleHeight - (2 * π) * crossing ^ 2| ≤ 2 * crossing := by
  have hπ : 0 < 2 * π := by positivity
  have hcross : 0 < crossing := by norm_num [crossing]
  have h := crossing_phase_coefficient
  rw [show sampleHeight / (2 * π) - crossing ^ 2 =
    (sampleHeight - (2 * π) * crossing ^ 2) / (2 * π) by field_simp,
    abs_div, abs_of_pos hπ, mul_div_cancel₀ _ hπ.ne', div_le_iff₀ hcross] at h
  exact h

private theorem norm_at_crossing (s : ℂ) (ht : s.im = sampleHeight) (hs : |s.re| ≤ 2) :
    ‖(2 * (π : ℂ) * I * (crossing : ℂ)^2 - s)‖ ≤ 2 + 2 * crossing := by
  let c : ℂ := 2 * (π : ℂ) * I * (crossing : ℂ)^2 - s
  have h : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
  have hre : c.re = -s.re := by
    unfold c
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re]
  have him : c.im = 2 * π * crossing^2 - sampleHeight := by
    unfold c
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_im, ht]
  change ‖c‖ ≤ _
  calc
    _ ≤ |c.re| + |c.im| := by
      conv_lhs => rw [h]
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        norm_add_le (c.re : ℂ) ((c.im : ℂ) * I)
    _ ≤ _ := by
      rw [hre, abs_neg, him, abs_sub_comm (2 * π * crossing ^ 2) sampleHeight]
      linarith [abs_height_gap]

theorem exponent_derivative_bound {s : ℂ} (ht : s.im = sampleHeight) (hs : |s.re| ≤ 2)
    {x : ℝ} (hx : |x| ≤ 6) {w : ℂ} (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) :
    ‖exponentDerivative s w‖ ≤ 200 := by
  let z := diskLine w
  have hπ : (2 * π : ℝ) ≤ 63 / 10 := by linarith [Real.pi_lt_d6]
  have hsq : ‖z^2 - (crossing : ℂ)^2‖ ≤ 10 * (2 * crossing + 10) := by
    rw [sq_sub_sq, norm_mul, mul_comm (10 : ℝ)]
    exact mul_le_mul (diskLine_sum_norm hx hw) (diskLine_displacement hx hw)
      (norm_nonneg _) (by norm_num [crossing])
  have hn : ‖2 * (π : ℂ) * I * z^2 - s‖ ≤
      (63 / 10 : ℝ) * (10 * (2 * crossing + 10)) + (2 + 2 * crossing) := by
    rw [show 2 * (π : ℂ) * I * z^2 - s =
      2 * π * I * (z^2 - (crossing : ℂ)^2) + (2 * π * I * (crossing : ℂ)^2 - s) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_at_crossing s ht hs))
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact mul_le_mul hπ hsq (norm_nonneg _) (by norm_num)
  have hlow : (0 : ℝ) < crossing - 10 := by norm_num [crossing]
  have hN0 : (0 : ℝ) ≤ (63 / 10 : ℝ) * (10 * (2 * crossing + 10)) + (2 + 2 * crossing) := by
    norm_num [crossing]
  unfold exponentDerivative
  rw [norm_div, norm_mul]
  refine le_trans (div_le_div₀ (mul_nonneg (by norm_num) hN0) (mul_le_mul speed_le hn (norm_nonneg _)
    (by norm_num)) hlow (diskLine_norm_lower hx hw)) ?_
  rw [div_le_iff₀ hlow]
  norm_num [crossing]

private theorem exponent_disk_variation {s : ℂ} (ht : s.im = sampleHeight) (hs : |s.re| ≤ 2)
    {x : ℝ} (hx : |x| ≤ 6) {w : ℂ} (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) :
    ‖principalExponent s w - principalExponent s (x : ℂ)‖ ≤ 25 := by
  let ball := closedBall (x : ℂ) (1 / 8)
  have h (v : ℂ) (hv : v ∈ ball) : ‖v - (x : ℂ)‖ ≤ 1 / 8 := by
    simpa [ball, mem_closedBall, dist_eq_norm] using hv
  have hder (v : ℂ) (hv : v ∈ ball) :
      HasDerivWithinAt (principalExponent s) (exponentDerivative s v) ball v :=
    (exponent_hasDerivAt (diskLine_re_pos hx (h v hv))).hasDerivWithinAt
  have hb (v : ℂ) (hv : v ∈ ball) : ‖exponentDerivative s v‖ ≤ 200 :=
    exponent_derivative_bound ht hs hx (h v hv)
  have hcv : Convex ℝ ball := convex_closedBall _ _
  have hc : (x : ℂ) ∈ ball := mem_closedBall_self (by norm_num)
  have hwb : w ∈ ball := by simpa [ball, mem_closedBall, dist_eq_norm] using hw
  have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hb hcv hc hwb
  linarith

private theorem center_numerator_bound {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) {x R : ℝ} (hx : |x| ≤ 6)
    (hph : phase sampleHeight crossing x ≤ R) :
    ‖Complex.exp (principalExponent s (x : ℂ))‖ ≤ 32 * Real.exp R := by
  have hLineRe := diskLine_re_pos hx (w := (x : ℂ)) (by norm_num)
  have hp : 0 < crossing := by norm_num [crossing]
  have hnlo : 1 ≤ ‖line crossing x‖ := by
    have h := diskLine_norm_lower hx (w := (x : ℂ)) (by norm_num)
    have h₁ : (1 : ℝ) ≤ crossing - 10 := by norm_num [crossing]
    exact h₁.trans (by simpa only [diskLine_ofReal] using h)
  have hNorm : 0 < ‖line crossing x‖ := zero_lt_one.trans_le hnlo
  have hLine : 0 < (line crossing x).re := by simpa only [diskLine_ofReal] using hLineRe
  have hpw : ‖line crossing x‖ ^ (-s.re) ≤ 32 := by
    calc
      _ ≤ ‖line crossing x‖ ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnlo (by linarith)
      _ ≤ (32 ^ (4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
        have h := norm_line_le hp.le x
        norm_num [crossing] at h ⊢
        linarith
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
        norm_num
  have heq : ‖Complex.exp (principalExponent s (x : ℂ))‖ =
      ‖line crossing x‖ ^ (-s.re) * Real.exp (phase sampleHeight crossing x) := by
    rw [principalExponent, diskLine_ofReal, Complex.exp_add, ← slantLog_eq_log hLine,
      ← slantCpow_eq_exp_mul_slantLog (line_ne_zero hp.ne' x), norm_mul,
      norm_slantCpow (line_ne_zero hp.ne' x), Complex.norm_exp_pi_mul_I_mul_sq,
      line_re, line_im, Complex.neg_re, Complex.neg_im, ht,
      show slantArg (line crossing x) * -sampleHeight =
        -(slantArg (line crossing x) * sampleHeight) by ring,
      Real.exp_neg, div_inv_eq_mul, mul_assoc, ← Real.exp_add, phase]
    congr 2
    ring
  rw [heq]
  exact mul_le_mul hpw (Real.exp_le_exp.2 hph) (Real.exp_nonneg _) (by norm_num)

private theorem principal_integrand_disk_bound_of_phase {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) (hs : |s.re| ≤ 2)
    {x R : ℝ} (hx : |x| ≤ 6) (hph : phase sampleHeight crossing x ≤ R)
    {w : ℂ} (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) :
    ‖principalIntegrand s w‖ ≤ 64 * Real.exp (R + 25) := by
  have h := (Complex.abs_re_le_norm _).trans (exponent_disk_variation ht hs hx hw)
  rw [Complex.sub_re] at h
  have hre : (principalExponent s w).re ≤ (principalExponent s (x : ℂ)).re + 25 := by
    linarith [(abs_le.mp h).2]
  have hnum : ‖Complex.exp (principalExponent s w)‖ ≤ 32 * Real.exp (R + 25) := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.2 hre).trans ?_
    rw [Real.exp_add, Real.exp_add, ← mul_assoc]
    have hc := center_numerator_bound ht hσ hx hph
    rw [Complex.norm_exp] at hc
    gcongr
  have hden := disk_sine_lower hw
  unfold principalIntegrand
  rw [norm_div, Complex.norm_two_mul_I_mul]
  calc
    _ ≤ (32 * Real.exp (R + 25)) / (2 * (1 / 4 : ℝ)) :=
      div_le_div₀ (by positivity) hnum (by norm_num) (by linarith)
    _ = _ := by ring

theorem principal_integrand_disk_bound {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) (hs : |s.re| ≤ 2)
    {x : ℝ} (hx : |x| ≤ 6) {w : ℂ} (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) :
    ‖principalIntegrand s w‖ ≤ 10^15 := by
  have hph : phase sampleHeight crossing x ≤ 1 / 3 := by
    nlinarith [sample_phase_le x, sq_nonneg (|x| - 1 / 3)]
  have he : Real.exp (1 / 3 : ℝ) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h25 : Real.exp 25 ≤ (3 : ℝ)^25 := by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 25
  calc
    _ ≤ 64 * Real.exp ((1 / 3 : ℝ) + 25) :=
      principal_integrand_disk_bound_of_phase ht hσ hs hx hph hw
    _ ≤ 64 * (2 * (3 : ℝ)^25) := by rw [Real.exp_add]; gcongr
    _ ≤ _ := by norm_num

theorem principal_integrand_endpoint_disk_bound {s : ℂ} (ht : s.im = sampleHeight)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) (hs : |s.re| ≤ 2)
    {x : ℝ} (hx : |x| = 6) {w : ℂ} (hw : ‖w - (x : ℂ)‖ ≤ 1 / 8) :
    ‖principalIntegrand s w‖ ≤ 1 / (2 : ℝ)^71 := by
  have hph : phase sampleHeight crossing x ≤ -96 := by
    have h := sample_phase_le x
    norm_num [hx] at h
    exact h
  refine (principal_integrand_disk_bound_of_phase ht hσ hs hx.le hph hw).trans ?_
  rw [show (-96 : ℝ) + 25 = -71 by norm_num, Real.exp_neg,
    mul_inv_le_iff₀ (Real.exp_pos _)]
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (5 / 2 : ℝ)^71 ≤ Real.exp 71 := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) he 71
  calc
    _ ≤ (1 / (2 : ℝ)^71) * (5 / 2 : ℝ)^71 := by norm_num
    _ ≤ _ := by gcongr

theorem integrand_eq_principal (s : ℂ) {w : ℂ} (hre : 0 < (diskLine w).re) :
    integrand s (diskLine w) = principalIntegrand s w := by
  rw [integrand, kernel_eq_div_two_mul_I_mul_sin,
    slantCpow_eq_exp_mul_slantLog (Complex.ne_zero_of_re_pos hre),
    slantLog_eq_log hre, ← mul_div_assoc, ← Complex.exp_add,
    principalIntegrand, principalExponent]

theorem principal_integrand_analyticAt (s : ℂ) {w : ℂ} (hre : 0 < (diskLine w).re)
    (hsin : Complex.sin ((π : ℂ) * diskLine w) ≠ 0) :
    AnalyticAt ℂ (principalIntegrand s) w := by
  have hline : AnalyticAt ℂ diskLine w := by unfold diskLine; fun_prop
  have hlog := hline.clog (Complex.mem_slitPlane_iff.2 (Or.inl hre))
  have hphase : AnalyticAt ℂ (principalExponent s) w := by
    unfold principalExponent
    fun_prop
  unfold principalIntegrand
  apply hphase.cexp.div (by fun_prop)
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsin

end FVLT.PhaseAwarePanels.FirstSampleDisk
