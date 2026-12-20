import Integral37
namespace FVLT.Curve37
open Real MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
def f (b t : ℝ) := -exp (-t) / (t+b)
def g (b t : ℝ) := exp (-t) * (1/(t+b)+1/(t+b)^2)

theorem integralG {b x : ℝ} (hb : 0 ≤ b) (hx : 0 < x) :
    IntegrableOn (g b) (Ioi x) ∧ (∫ t in Ioi x, g b t) = exp (-x)/(x+b) := by
  have deriv (t : ℝ) (ht : t ∈ Ici x) : HasDerivAt (f b) (g b t) t := by
    have h : 0 < t := hx.trans_le ht
    have hn : t+b ≠ 0 := by positivity
    unfold f g
    convert ((((hasDerivAt_id' t).neg.exp).neg).div ((hasDerivAt_id' t).add_const b) hn) using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have pos (t : ℝ) (ht : t ∈ Ioi x) : 0 ≤ g b t := by
    have h : 0 < t := hx.trans ht
    unfold g; positivity
  have lim : Tendsto (f b) atTop (𝓝 0) := by
    have u := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    have t : Tendsto (fun z : ℝ => z+b) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    exact u.div_atTop t
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' deriv pos lim,by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' deriv pos lim]; simp [f,neg_div]⟩

theorem enclose {x : ℝ} (hx : 0 < x) :
    exp (-x)/(x+1) ≤ E1 x ∧ E1 x ≤ (exp (-x)/x + exp (-x)/(x+2))/2 := by
  have good : IntegrableOn (fun t => exp (-t)/t) (Ioi x) := by
    apply Integrable.mono_nonneg ((integrableOn_exp_neg_Ioi x).div_const x)
      (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact div_nonneg (exp_pos _).le (hx.trans ht).le
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact div_le_div_of_nonneg_left (exp_pos _).le hx (le_of_lt ht)
  obtain ⟨i0,h0⟩ := integralG (b:=0) (by norm_num) hx
  obtain ⟨i1,h1⟩ := integralG (b:=1) (by norm_num) hx
  obtain ⟨i2,h2⟩ := integralG (b:=2) (by norm_num) hx
  unfold E1
  constructor
  · rw [← h1]
    apply setIntegral_mono_on i1 good measurableSet_Ioi
    intro t ht
    have hp : 0 < t := hx.trans ht
    unfold g
    field_simp
    linarith
  · rw [add_zero] at h0
    rw [← h0,← h2,← integral_add i0 i2,← integral_div]
    apply setIntegral_mono_on good ((i0.add i2).div_const _) measurableSet_Ioi
    intro t ht
    have hp : 0 < t := hx.trans ht
    change exp (-t)/t ≤ (g 0 t + g 2 t)/2
    simp only [g,add_zero]
    field_simp
    linarith

theorem scaleBox : 103/100 < c37 ∧ c37 < 104/100 := by
  unfold c37
  have a : Real.sqrt 37 < 609/100 := by rw [Real.sqrt_lt' (by norm_num : (0:ℝ)<609/100)]; norm_num
  have b : 606/100 < Real.sqrt 37 := by rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 606/100)]; norm_num
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith [Real.pi_gt_d2,Real.pi_lt_d2]

theorem decayBox : 35/100 < exp (-c37) ∧ exp (-c37) < 36/100 := by
  have a := Real.add_one_le_exp (1-c37)
  have b := Real.add_one_le_exp (c37-1)
  rw [sub_eq_add_neg,Real.exp_add] at a
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg] at b
  have e : 0 < exp 1 := exp_pos _
  have h := mul_le_mul_of_nonneg_right b e.le
  rw [mul_assoc, inv_mul_cancel₀ e.ne',mul_one] at h
  constructor
  · by_contra! le
    nlinarith [scaleBox.2,Real.exp_one_lt_d9]
  · rw [Real.exp_neg,inv_eq_one_div,div_lt_iff₀ (exp_pos _)]
    nlinarith [scaleBox.1,Real.exp_one_gt_d9]

#print axioms enclose
#print axioms decayBox
end
end FVLT.Curve37
