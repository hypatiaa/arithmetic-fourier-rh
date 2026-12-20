import Central37
namespace FVLT.Curve37
open Real MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1400000

def kernel (b t : ℝ) := exp (-b*t)
def logKernel (b t : ℝ) := log t * kernel b t

theorem expInt {b : ℝ} (hb : 0 < b) :
    IntegrableOn (kernel b) (Ioi 1) ∧ (∫ t in Ioi (1:ℝ), kernel b t) = exp (-b)/b := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<0)
    (by norm_num : (0:ℝ)<1) hb
  simp only [rpow_zero,rpow_one,one_mul] at hi
  refine ⟨hi.mono_set (Ioi_subset_Ioi (by norm_num)),?_⟩
  have v := integral_comp_mul_left_Ioi (fun t => exp (-t)) 1 hb
  rw [integral_exp_neg_Ioi] at v
  simpa [kernel,neg_mul,div_eq_mul_inv,mul_comm] using v

theorem logInt {b : ℝ} (hb : 0 < b) :
    IntegrableOn (logKernel b) (Ioi 1) ∧ (∫ t in Ioi (1:ℝ), logKernel b t) = E1 b/b := by
  have major := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<1)
    (by norm_num : (0:ℝ)<1) hb
  simp only [rpow_one] at major
  have comp (t : ℝ) (ht : 1 < t) : 0 ≤ logKernel b t ∧ logKernel b t ≤ t * exp (-b*t) :=
    ⟨mul_nonneg (log_nonneg ht.le) (exp_pos _).le,
     mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by linarith : 0<t)]) (exp_pos _).le⟩
  have hlog : IntegrableOn (logKernel b) (Ioi 1) := by
    apply Integrable.mono_nonneg (major.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1)))
      (Measurable.aestronglyMeasurable (by unfold logKernel kernel; fun_prop))
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht using (comp t ht).1
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht using (comp t ht).2
  refine ⟨hlog,?_⟩
  have hie : IntegrableOn (fun t => t⁻¹ * kernel b t) (Ioi (1:ℝ)) := by
    apply Integrable.mono_nonneg (expInt hb).1
      (Measurable.aestronglyMeasurable (by unfold kernel; fun_prop))
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have h : 1 < t := ht
      unfold kernel; positivity
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ (le_of_lt ht))
  have lim : Tendsto (logKernel b) atTop (𝓝 0) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb
    simp only [rpow_one] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      ((eventually_gt_atTop 1).mono fun t h => (comp t h).1)
      ((eventually_gt_atTop 1).mono fun t h => (comp t h).2)
  have uv : IntegrableOn (fun t => log t * (-b * kernel b t)) (Ioi (1:ℝ)) := by
    have eq : (fun t => log t * (-b * kernel b t)) = (fun t => -b * logKernel b t) := by ext; unfold logKernel; ring
    rw [eq]; exact hlog.const_mul _
  have start : Tendsto (logKernel b) (𝓝[>] 1) (𝓝 0) := by
    have h : ContinuousAt (logKernel b) 1 := by unfold logKernel kernel; fun_prop (disch:=norm_num)
    simpa [show logKernel b 1 = 0 by simp [logKernel]] using h.continuousWithinAt (s := Ioi 1) |>.tendsto
  have parts := integral_Ioi_mul_deriv_eq_deriv_mul (u:=log) (v:=kernel b)
    (u':=fun t => t⁻¹) (v':=fun t => -b * kernel b t)
    (fun t ht => hasDerivAt_log (ne_of_gt (lt_trans zero_lt_one ht)))
    (fun t _ => by unfold kernel; simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-b)).exp)
    uv hie start lim
  have xi := integral_comp_mul_left_Ioi (fun t => exp (-t)/t) 1 hb
  rw [mul_one,smul_eq_mul,← div_eq_inv_mul] at xi
  have hv : (∫ t in Ioi (1:ℝ), t⁻¹ * kernel b t) = E1 b := by
    have e : (fun t => t⁻¹ * kernel b t) = fun t => b * (exp (-(b*t))/(b*t)) := by
      ext t
      unfold kernel
      rw [neg_mul]
      field_simp
    rw [e,integral_const_mul,xi,mul_div_cancel₀ _ hb.ne']
    rfl
  rw [hv,show (fun t => log t * (-b * kernel b t)) = (fun t => -b * logKernel b t)
    by ext; unfold logKernel; ring,integral_const_mul] at parts
  rw [eq_div_iff hb.ne']
  linarith

#print axioms logInt
end
end FVLT.Curve37
