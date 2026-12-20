import Coordinates37
namespace FVLT.Curve37
open WeierstrassCurve Affine.Point
noncomputable section
set_option maxHeartbeats 2000000

def squareTest (z : ℤ) : Bool :=
  decide (0 ≤ z) && (Nat.sqrt z.natAbs ^ 2 == z.natAbs)

theorem finiteBox : ∀ i : Fin 15, ∀ j : Fin 7,
    let a : ℤ := i.val - (7:ℤ)
    let d : ℤ := j.val + (1:ℤ)
    squareTest (d*(4*a^3-4*a*d^2+d^3)) = true →
    a = -d ∨ a=0 ∨ a=d ∨ a=2*d ∨ a=6*d ∨ 4*a=d := by
  decide +kernel

theorem box {x y : ℚ} (h : y^2+y=x^3-x) (ha : x.num.natAbs < 8) (hd : x.den < 8) :
    x = -1 ∨ x=0 ∨ x=1 ∨ x=2 ∨ x=6 ∨ x=1/4 := by
  let a := x.num
  let d : ℤ := x.den
  have hp := x.den_pos
  have ht : (a:ℚ) = x*d := by simp [a,d,Rat.mul_den_eq_num]
  have sq : IsSquare (d*(4*a^3-4*a*d^2+d^3)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(2*y+1)*(d:ℚ)^2,?_⟩
    push_cast
    rw [ht]
    linear_combination -4*(x.den:ℚ)^4*h
  have hs : squareTest (d*(4*a^3-4*a*d^2+d^3)) = true := by
    obtain ⟨z,hz⟩ := sq
    rw [hz]
    simp [squareTest,mul_self_nonneg,Int.natAbs_mul,Nat.sqrt_eq,pow_two]
  have H := finiteBox ⟨(a+7).toNat,by unfold a; omega⟩ ⟨x.den-1,by omega⟩
  dsimp only at H
  rw [show ((a+7).toNat:ℤ)-7=a by unfold a; omega,
      show ((x.den-1:ℕ):ℤ)+1=d by unfold d; omega] at H
  have he : (a:ℚ) = -d ∨ (a:ℚ)=0 ∨ (a:ℚ)=d ∨ (a:ℚ)=2*d ∨ (a:ℚ)=6*d ∨ 4*(a:ℚ)=d := by
    exact_mod_cast H hs
  rw [ht] at he
  have hn : (d:ℚ) ≠ 0 := by unfold d; positivity
  rcases he with e|e|e|e|e|e
  · left; apply mul_right_cancel₀ hn; linarith
  · right; left; apply mul_right_cancel₀ hn; linarith
  · right; right; left; apply mul_right_cancel₀ hn; linarith
  · right; right; right; left; exact mul_right_cancel₀ hn e
  · right; right; right; right; left; exact mul_right_cancel₀ hn e
  · right; right; right; right; right; apply mul_right_cancel₀ hn; linarith
#print axioms box
end
end FVLT.Curve37
