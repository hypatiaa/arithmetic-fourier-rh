import ShaDescent37
namespace FVLT.Curve37
open WeierstrassCurve Affine.Point
noncomputable section
set_option maxHeartbeats 1200000
variable {F : Type*} [Field F] [CharZero F]

def classValue (r : F) (Q : E.Point) : F := if Q = 0 then 1 else (X Q : F) - r

omit [CharZero F] in
theorem affineValue (r : F) {x y : ℚ} (h : E.Nonsingular x y) :
    classValue r (.some x y h) = (x:F) - r := by
  rw [classValue,ite_eq_right (by intro e; cases e)]
  rfl

theorem noVertical {x y : ℚ} (h : E.Nonsingular x y) : y ≠ E.negY x y := by
  intro he
  have z := torsionFree (.some x y h) 2 (by decide)
    (by rw [two_smul]; exact add_self_of_Y_eq he)
  cases z

theorem noRootPoint {x y : ℚ} (h : E.Nonsingular x y) : 4*x^3-4*x+1 ≠ 0 := by
  have t := noVertical h
  simp [E,Affine.negY] at t
  have u : 2*y+1 ≠ 0 := by intro e; apply t; linarith
  convert pow_ne_zero 2 u using 1
  linarith [(equation x y).mp h.1]

theorem doubleClass (r : F) (hr : 4*r^3-4*r+1 = 0) (Q : E.Point) :
    ∃ z : F, classValue r (Q+Q) = z^2 := by
  cases Q with
  | zero => exact ⟨1,by change classValue r (0+0) = _; simp [classValue]⟩
  | some x y h =>
    let Q : E.Point := .some x y h
    have hy := noVertical h
    have hn : Q+Q ≠ 0 := by
      rw [show Q+Q = _ from add_self_of_Y_ne (h₁ := h) hy]
      intro e; cases e
    have hx : X (Q+Q) = (x^4+2*x^2-2*x+1)/(4*x^3-4*x+1) := by
      unfold X Q
      rw [xRep_add_self_of_Y_ne h hy]
      norm_num [E,b₂,b₄,b₆,b₈]
      ring_nf
    have d : 4*(x:F)^3-4*x+1 ≠ 0 := by exact_mod_cast noRootPoint h
    have e : 4*(x:F)^3-4*x+1 = (2*(y:F)+1)^2 := by
      exact_mod_cast (show 4*x^3-4*x+1 = (2*y+1)^2 by linarith [(equation x y).mp h.1])
    refine ⟨((x:F)^2-2*r*x+1-2*r^2)/(2*y+1),?_⟩
    change classValue r (Q+Q) = _
    rw [classValue,ite_eq_right hn,hx]
    push_cast
    rw [div_pow,← e]
    apply (eq_div_iff d).mpr
    rw [sub_mul,div_mul_cancel₀ _ d]
    linear_combination -(2*(x:F)+r)*hr

theorem doublePositive (Q : E.Point) : 0 < classValue high (Q+Q) := by
  obtain ⟨z,e⟩ := doubleClass high rootSpec.2.2.1 Q
  have ne (R : E.Point) : classValue high R ≠ 0 := by
    cases R with
    | zero => change classValue high 0 ≠ 0; simp [classValue]
    | some x y h =>
      rw [affineValue]
      intro eq
      have t := rootSpec.2.2.1
      rw [← sub_eq_zero.mp eq] at t
      unfold cubic at t
      exact noRootPoint h (by exact_mod_cast t)
  exact lt_of_le_of_ne (by rw [e]; exact sq_nonneg _) (ne _).symm

#print axioms doublePositive
end
end FVLT.Curve37
