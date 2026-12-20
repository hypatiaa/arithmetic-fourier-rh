import Differential37
import AgmLimit37
namespace FVLT.Curve37
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2500000

theorem weightEq {x : ℝ} (hx : 0 < cubic x) : weight x = 2*density x := by
  rw [weight,(chart hx).2.1,(chart hx).2.2,two_mul]

theorem gapEq (u : ℝ) : (gap u : ℝ) = √(high-u) := rfl
theorem lm37 : low < mid := rootSpec.2.2.2.1
theorem mh37 : mid < high := rootSpec.2.2.2.2
theorem lh37 : low < high := lm37.trans mh37

theorem outer :
    (∫ x in Ioi high, weight x) = 2 * J (gap low) (gap mid) := by
  let f (t : ℝ) := high + t^2
  have im : f '' Ioi 0 = Ioi high := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact lt_add_of_pos_right _ (pow_pos (show 0 < t from ht) _)
    · intro hx
      refine ⟨√(x-high),Real.sqrt_pos.mpr (sub_pos.mpr hx),?_⟩
      unfold f
      rw [Real.sq_sqrt (sub_nonneg.mpr (le_of_lt hx))]
      ring
  have hd (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : HasDerivWithinAt f (2*t) (Ioi 0) t := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [f] using ((hasDerivAt_id' t).pow 2).const_add high
  have inj : InjOn f (Ioi 0) := by
    intro t ht u hu e
    unfold f at e
    exact (sq_eq_sq₀ (le_of_lt ht) (le_of_lt hu)).mp (add_left_cancel e)
  rw [← im,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd inj,J,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  have p := (positiveLocus (f t)).mpr (Or.inr (lt_add_of_pos_right _ (pow_pos ht 2)))
  dsimp only
  rw [weightEq p,smul_eq_mul,abs_of_pos (by positivity : 0<2*t)]
  unfold density gk
  have e : √(cubic (f t)) = 2*t*√((t^2+(gap low : ℝ)^2)*(t^2+(gap mid : ℝ)^2)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq p.le (by positivity),← pow_two,mul_pow,Real.sq_sqrt (by positivity),
      gapEq,gapEq,Real.sq_sqrt (sub_nonneg.mpr lh37.le),Real.sq_sqrt (sub_nonneg.mpr mh37.le),
      cubicFactors]
    unfold f
    ring
  rw [e]
  field_simp

def oval (t : ℝ) := low + (mid-low)*(high-low)/(high-low+t^2)
def speed (t : ℝ) := 2*(mid-low)*(high-low)*t/(high-low+t^2)^2

theorem ovalImage : oval '' Ioi 0 = Ioo low mid := by
  have a := sub_pos.mpr lh37
  have d := sub_pos.mpr lm37
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    change 0 < t at ht
    unfold oval
    refine ⟨lt_add_of_pos_right _ (by positivity),?_⟩
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos d (sq_pos_of_pos ht)]
  · rintro ⟨h,k⟩
    have e := sub_pos.mpr h
    have j := sub_pos.mpr k
    let r := (high-low)*(mid-x)/(x-low)
    have hr : 0 < r := by unfold r; positivity
    refine ⟨√r,Real.sqrt_pos.mpr hr,?_⟩
    rw [oval,Real.sq_sqrt hr.le]
    rw [← eq_sub_iff_add_eq',div_eq_iff (by positivity)]
    unfold r
    field_simp
    ring

theorem ovalDensity {t : ℝ} (ht : 0<t) :
    |-speed t| • weight (oval t) = 2*gk (gap low) (gap mid) t := by
  have a := sub_pos.mpr lh37
  have b := sub_pos.mpr mh37
  have d := sub_pos.mpr lm37
  have sp : 0 < speed t := by unfold speed; positivity
  have p := (positiveLocus (oval t)).mpr (Or.inl (by rw [← ovalImage]; exact ⟨t,ht,rfl⟩))
  have e : √(cubic (oval t)) = speed t * √((t^2+(gap low : ℝ)^2)*(t^2+(gap mid : ℝ)^2)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq p.le (by positivity),← pow_two,mul_pow,Real.sq_sqrt (by positivity),
      gapEq,gapEq,Real.sq_sqrt a.le,Real.sq_sqrt b.le,cubicFactors]
    unfold speed oval
    field_simp
    ring
  rw [smul_eq_mul,abs_neg,abs_of_pos sp,weightEq p,density,gk,e]
  field_simp

theorem inner :
    (∫ x in Ioo low mid, weight x) = 2 * J (gap low) (gap mid) := by
  have a := sub_pos.mpr lh37
  have d := sub_pos.mpr lm37
  have hd (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt oval (-speed t) (Ioi 0) t := by
    apply HasDerivAt.hasDerivWithinAt
    unfold oval speed
    convert (((hasDerivAt_const t ((mid-low)*(high-low))).div
      (((hasDerivAt_id' t).pow 2).const_add (high-low)) (by dsimp; positivity)).const_add low) using 1
    norm_num
    ring
  have inj : InjOn oval (Ioi 0) := by
    intro t ht u hu h
    unfold oval at h
    have e := (div_eq_div_iff (by positivity : high-low+t^2 ≠ 0)
      (by positivity : high-low+u^2 ≠ 0)).mp (add_left_cancel h)
    have j := mul_left_cancel₀ (mul_pos d a).ne' e
    exact (sq_eq_sq₀ (le_of_lt ht) (le_of_lt hu)).mp (add_left_cancel j.symm)
  rw [← ovalImage,integral_image_eq_integral_abs_deriv_smul (f':=fun t => -speed t)
    measurableSet_Ioi hd inj,J,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => ovalDensity ht

theorem periodIdentity : realPeriod = omega37 := by
  have a : 0 < gap low := show (0:ℝ)< √(high-low) from Real.sqrt_pos.mpr (sub_pos.mpr lh37)
  have b : 0 < gap mid := show (0:ℝ)< √(high-mid) from Real.sqrt_pos.mpr (sub_pos.mpr mh37)
  rw [realPeriod,inner,outer,gaussAGM a b,omega37,mean]
  ring

#print axioms periodIdentity
end
end FVLT.Curve37
