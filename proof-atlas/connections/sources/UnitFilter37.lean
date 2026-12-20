import Parity37
namespace FVLT.Curve37.Two
noncomputable section
set_option maxHeartbeats 1600000
variable {F : Type*} [Field F]

def U (r : F) := 4*r^2-3
def V (r : F) := 2*r-1

theorem inverses (r : F) (hr : 4*r^3-4*r+1 = 0) :
    U r * (1-4*r-4*r^2) = 1 ∧ V r * (4*r^2+2*r-3) = 1 := by
  unfold U V
  constructor
  · linear_combination (-4*r-4)*hr
  · linear_combination 2*hr

theorem oddUnit (r : F) (hr : 4*r^3-4*r+1 = 0) :
    -r = U r * (2*r^2+2*r-1)^2 := by
  unfold U
  linear_combination -(4*r^3+8*r^2+r-3)*hr

theorem unitSigns :
    0 < U low ∧ U mid < 0 ∧ U high < 0 ∧
    V low < 0 ∧ V mid < 0 ∧ 0 < V high := by
  have l : low ∈ Set.Ioo (-(6:ℝ)/5) (-1) := roots.1.choose_spec.1
  have m : mid ∈ Set.Ioo ((1:ℝ)/5) (3/10) := roots.2.1.choose_spec.1
  have h : high ∈ Set.Ioo ((4:ℝ)/5) (9/10) := roots.2.2.choose_spec.1
  have neg : U high < 0 := by
    by_contra! a
    have t := mul_nonneg a (sq_nonneg (2*high^2+2*high-1))
    rw [← oddUnit high rootSpec.2.2.1] at t
    linarith [h.1]
  refine ⟨?_,?_,neg,?_,?_,?_⟩ <;> simp only [U,V] <;> nlinarith [l.2,m.1,m.2,h.1]

def unitRep (a b c : Bool) (r : F) :=
  (if a then (-1:F) else 1) * (if b then V r else 1) * (if c then U r else 1)

def realAllowed (a b c : Bool) :=
  0 < unitRep a b c low ∧ 0 < unitRep a b c mid * unitRep a b c high

theorem filterUnits (a b c : Bool) : realAllowed a b c ↔ a = false ∧ b = false := by
  obtain ⟨ul,um,uh,vl,vm,vh⟩ := unitSigns
  have u := mul_pos_of_neg_of_neg um uh
  have v := mul_neg_of_neg_of_pos vm vh
  have w := mul_neg_of_pos_of_neg u v
  cases a <;> cases b <;> cases c <;> simp [realAllowed,unitRep,ul,vl,u,
    not_lt.mpr ul.le,not_lt.mpr vl.le,not_lt.mpr v.le,mul_neg_of_neg_of_pos vl ul]
  nlinarith [mul_neg_of_neg_of_pos vl ul]

theorem unitRepresented [CharZero F] (r : F) (hr : 4*r^3-4*r+1 = 0)
    (Q : E.Point) : ∃ z : F, classValue r Q = (if parity Q = 0 then 1 else U r)*z^2 := by
  rcases twoCases Q with ⟨R,rfl⟩|⟨R,rfl⟩
  · obtain ⟨z,e⟩ := doubleClass r hr R
    exact ⟨z,by simp [parityDouble,e]⟩
  obtain ⟨z,e⟩ := oddClass r hr R
  refine ⟨(2*r^2+2*r-1)*z,?_⟩
  rw [e,oddUnit r hr,map_add,parityDouble,parityP]
  simp
  ring

#print axioms filterUnits
#print axioms unitRepresented
end
end FVLT.Curve37.Two
