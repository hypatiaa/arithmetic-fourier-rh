import Formula37
namespace FVLT.Curve37
open Real MeasureTheory Set Filter
noncomputable section

def E1 (x : ℝ) := ∫ t in Ioi x, Real.exp (-t)/t
def c37 := 2 * Real.pi / Real.sqrt 37
theorem scale : 1 < c37 := by
  rw [c37,lt_div_iff₀ (by positivity)]
  have h : Real.sqrt 37 < 61/10 := by rw [Real.sqrt_lt' (by norm_num : (0:ℝ)<61/10)]; norm_num
  linarith [Real.pi_gt_d2]

theorem integralBound {x : ℝ} (hx : 0 < x) :
    0 ≤ E1 x ∧ E1 x ≤ exp (-x)/x := by
  have major := (integrableOn_exp_neg_Ioi x).div_const x
  have cmp (t : ℝ) (ht : t ∈ Ioi x) : exp (-t)/t ≤ exp (-t)/x :=
    div_le_div_of_nonneg_left (exp_pos _).le hx (le_of_lt ht)
  have good : IntegrableOn (fun t => exp (-t)/t) (Ioi x) := by
    apply Integrable.mono_nonneg major (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact div_nonneg (exp_pos _).le (hx.trans ht).le
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact cmp t ht
  unfold E1
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (exp_pos _).le (hx.trans ht).le
  · apply (setIntegral_mono_on good major measurableSet_Ioi cmp).trans
    rw [integral_div,integral_exp_neg_Ioi]

def term (a : ℕ → ℝ) (n : ℕ) := 2*a n/n * E1 (c37*n)
theorem termBound (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (ha : |a n| ≤ (n:ℝ)^2) :
    |term a n| ≤ 2*(1/2:ℝ)^n := by
  have hp : (0:ℝ)<n := by positivity
  have h : (n:ℝ) ≤ c37*n := le_mul_of_one_le_left hp.le scale.le
  obtain ⟨lo,hi⟩ := integralBound (hp.trans_le h)
  have he : exp (-(c37*n)) ≤ (1/2:ℝ)^n := by
    rw [exp_neg,one_div,inv_pow]
    apply (inv_le_inv₀ (exp_pos _) (by positivity : (0:ℝ)<2^n)).mpr
    calc
      _ ≤ exp 1 ^ n := by gcongr; exact Real.exp_one_gt_two.le
      _ ≤ _ := by rw [Real.exp_one_pow]; exact Real.exp_le_exp.mpr h
  have hE := hi.trans ((div_le_div_of_nonneg_left (exp_pos _).le hp h).trans (div_le_div_of_nonneg_right he hp.le))
  rw [term,abs_mul,abs_div,abs_mul,abs_of_nonneg lo,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*(n:ℝ)^2/n * ((1/2:ℝ)^n/n) := by gcongr
    _ = _ := by field_simp

theorem tailBound (a : ℕ → ℝ) (ha : ∀ n ≥ 13, |a n| ≤ (n:ℝ)^2) (i : ℕ) :
    |term a (i+13)| ≤ (1/4096:ℝ)*(1/2)^i := by
  apply (termBound a _ (by omega : 0 < i+13) (ha _ (by omega))).trans
  rw [pow_add]
  exact le_of_eq (by ring)

#print axioms tailBound
end
end FVLT.Curve37
