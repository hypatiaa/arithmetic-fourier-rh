import DoubleClass37
namespace FVLT.Curve37
open WeierstrassCurve Affine.Point
noncomputable section
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharZero F]

theorem classNe (r : F) (hr : 4*r^3-4*r+1 = 0) (Q : E.Point) :
    classValue r Q ≠ 0 := by
  cases Q with
  | zero => change classValue r 0 ≠ 0; simp [classValue]
  | some x y h =>
    rw [affineValue]
    intro e
    rw [← sub_eq_zero.mp e] at hr
    exact noRootPoint h (by exact_mod_cast hr)

theorem chordClass {x y r : F} (hr : 4*r^3-4*r+1 = 0)
    (he : y^2+y=x^3-x) (hx : x ≠ 0) :
    (-r)*(x-r)*((y/x)^2-x-r) = (r*(y/x)+1/2)^2 := by
  field_simp
  linear_combination -4*r*x*he - x^2*hr

theorem oddClass (r : F) (hr : 4*r^3-4*r+1 = 0) (Q : E.Point) :
    ∃ z : F, classValue r (Q+Q+P) = -r*z^2 := by
  have e := doubleClass r hr Q
  have pos := doublePositive Q
  generalize Q+Q = R at *
  cases R with
  | zero =>
    refine ⟨1,?_⟩
    change classValue r (0+P) = _
    rw [zero_add,P,affineValue]
    simp
  | some x y h =>
    rw [affineValue] at pos
    have hi : high ∈ Set.Ioo ((4:ℝ)/5) (9/10) := roots.2.2.choose_spec.1
    have x0 : x ≠ 0 := by intro a; rw [a,Rat.cast_zero] at pos; linarith [hi.1]
    have rx : (x:F) ≠ 0 := by exact_mod_cast x0
    have eq : (y:F)^2+y=(x:F)^3-x := by exact_mod_cast (equation _ _).mp h.1
    have c := chordClass hr eq rx
    obtain ⟨w,hw⟩ := e
    have ne := classNe r hr (.some x y h)
    rw [affineValue] at hw ne
    rw [hw] at ne c
    have nw : w ≠ 0 := fun t => ne (by rw [t]; ring)
    have nr : r ≠ 0 := by intro t; rw [t] at hr; norm_num at hr
    refine ⟨(r*(y/x)+1/2)/(r*w),?_⟩
    rw [P,add_some (fun e => x0 e.1),affineValue,Affine.slope_of_X_ne x0]
    norm_num [Affine.addX,E]
    rw [div_pow _ (r*w),← c]
    field_simp

#print axioms oddClass
end
end FVLT.Curve37
