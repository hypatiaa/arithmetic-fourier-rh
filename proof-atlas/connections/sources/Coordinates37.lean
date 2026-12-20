import Orbit37
namespace FVLT.Curve37
open WeierstrassCurve Affine.Point
noncomputable section

def X (Q : E.Point) := Q.xRep 0
def A (Q : E.Point) := (X Q).num
def B (Q : E.Point) : ℤ := if Q = 0 then 0 else ((X Q).den : ℤ)
theorem reprXY (Q : E.Point) :
    IsCoprime (A Q) (B Q) ∧ 0 < heightSize (A Q) (B Q) ∧
    Q.naiveHeight = Real.log (heightSize (A Q) (B Q)) := by
  rw [naiveHeight_eq_logHeight₁,Height.logHeight₁_eq_log_mulHeight₁,Rat.mulHeight₁_eq_max]
  by_cases h : Q = 0
  · subst Q; norm_num [A,B,X,xRep,heightSize]
  simp only [B,ite_eq_right h,A,X,heightSize]
  refine ⟨Rat.isCoprime_num_den _,lt_max_of_lt_right ?_,?_⟩
  · rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    positivity
  · simp

theorem cross (Q : E.Point) :
    (dbl (A Q,B Q)).1 * B (Q+Q) = (dbl (A Q,B Q)).2 * A (Q+Q) := by
  have rel (R : E.Point) : (A R : ℚ) = X R * B R ∨ R = 0 := by
    by_cases h : R = 0
    · exact Or.inr h
    left
    simp [A,B,h,Rat.mul_den_eq_num]
  cases Q with
  | zero =>
    rw [show (Affine.Point.zero : E.Point) = 0 from rfl,zero_add]
    norm_num [A,B,X,xRep,dbl]
  | some x y h =>
    let Q : E.Point := .some x y h
    have hx : (A Q : ℚ) = x * B Q := (rel Q).resolve_right (by unfold Q; intro e; cases e)
    have eq := (equation x y).mp h.1
    change (dbl (A Q,B Q)).1 * B (Q+Q) = (dbl (A Q,B Q)).2 * A (Q+Q)
    apply Int.cast_injective (α := ℚ)
    simp only [dbl,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,hx]
    by_cases hy : y = E.negY x y
    · have hh : Q+Q = 0 := add_self_of_Y_eq hy
      have hb : B (Q+Q) = 0 := by simp [hh,B]
      simp [E,Affine.negY] at hy
      rw [hb,Int.cast_zero,mul_zero]
      have he : 2*y+1=0 := by linarith
      linear_combination (B Q : ℚ)^4 * (A (Q+Q) : ℚ) * (4*eq - (2*y+1)*he)
    have hn : Q+Q ≠ 0 := by
      rw [show Q+Q = _ from add_self_of_Y_ne (h₁ := h) hy]
      intro e; cases e
    have hn' : 4*x^3-4*x+1 ≠ 0 := by
      simp [E,Affine.negY] at hy
      have ht : 2*y+1 ≠ 0 := by intro he; apply hy; linarith
      convert pow_ne_zero 2 ht using 1
      linarith
    have hr : X (Q+Q) = (x^4+2*x^2-2*x+1)/(4*x^3-4*x+1) := by
      unfold X Q
      rw [xRep_add_self_of_Y_ne h hy]
      norm_num [E,b₂,b₄,b₆,b₈]
      ring_nf
    rw [(rel (Q+Q)).resolve_right hn,hr]
    have ht := div_mul_cancel₀ (x^4+2*x^2-2*x+1) hn'
    linear_combination -(B Q : ℚ)^4 * (B (Q+Q) : ℚ) * ht

theorem proportional {a b c d : ℤ} (cop : IsCoprime c d) (h : a*d=b*c) :
    ∃ k : ℤ, a=k*c ∧ b=k*d := by
  obtain ⟨u,v,e⟩ := cop
  refine ⟨u*a+v*b,?_,?_⟩
  · linear_combination -a*e + v*h
  · linear_combination -b*e - u*h

theorem scaled (Q : E.Point) :
    ∃ k : ℤ, k ∣ 37 ∧ dbl (A Q,B Q) = (k*A (Q+Q),k*B (Q+Q)) := by
  obtain ⟨k,h1,h2⟩ := proportional (reprXY (Q+Q)).1 (cross Q)
  exact ⟨k,divisor (reprXY Q).1 (by rw [h1]; exact dvd_mul_right _ _)
    (by rw [h2]; exact dvd_mul_right _ _),Prod.ext h1 h2⟩
#print axioms scaled

#print axioms reprXY
#print axioms cross
end
end FVLT.Curve37
