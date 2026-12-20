import Gauss37
namespace FVLT.Curve37
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
def changeG (a b t : ℝ) := (t-a*b/t)/2
def changeD (a b t : ℝ) := (1+a*b/t^2)/2

theorem changeOnto {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    changeG a b '' Ioi 0 = univ := by
  apply eq_univ_of_forall
  intro y
  let r := √(y^2+a*b)
  have e : r^2 = y^2+a*b := Real.sq_sqrt (by positivity)
  have t : -y < r := by
    have h : 0 < r := by unfold r; positivity
    nlinarith [mul_pos ha hb]
  have p : 0 < y+r := by linarith
  refine ⟨y+r,p,?_⟩
  unfold changeG
  field_simp
  nlinarith

theorem changeJac {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : 0<t) :
    |changeD a b t| • gk (√(a*b)) ((a+b)/2) (changeG a b t) = 2*gk a b t := by
  have d : 0 < changeD a b t := by unfold changeD; positivity
  have sq : √(((changeG a b t)^2 + (√(a*b))^2) * ((changeG a b t)^2 + ((a+b)/2)^2)) =
      changeD a b t / 2 * √((t^2+a^2)*(t^2+b^2)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),← pow_two,mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    unfold changeG changeD
    field_simp
    ring
  unfold gk
  rw [smul_eq_mul,abs_of_pos d,sq]
  field_simp

theorem landen {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    J (√(a*b)) ((a+b)/2) = J a b := by
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (changeG a b) (changeD a b t) (Ioi 0) t := by
    change 0 < t at ht
    apply HasDerivAt.hasDerivWithinAt
    unfold changeG changeD
    convert ((hasDerivAt_id' t).sub ((hasDerivAt_const t (a*b)).div (hasDerivAt_id' t) ht.ne')).div_const 2 using 1
    ring
  have inj : InjOn (changeG a b) (Ioi 0) := by
    apply StrictMonoOn.injOn
    intro x hx y hy h
    have k := div_le_div_of_nonneg_left (mul_pos ha hb).le (show 0 < x from hx) h.le
    unfold changeG
    linarith
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd inj
    (gk (√(a*b)) ((a+b)/2))
  rw [changeOnto ha hb,setIntegral_univ,evenIntegral (by positivity) (by positivity)] at e
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [e,J,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => changeJac ha hb ht
#print axioms landen
end
end FVLT.Curve37
