import KummerLift37Rat
import Cover37
namespace FVLT.Curve37.Lift
open FVLT.Curve37.Two
noncomputable section

/-- The remaining arithmetic input on the actual quotient of pairs. -/
structure SquareLabels where
  f : Descent → K37
  separates : ∀ s t (x y : K37), x ≠ 0 → y ≠ 0 → f s * x^2 = f t * y^2 → s = t
  reduce : ∀ s, ∃ a b c : Bool, realAllowed a b c ∧
    ∃ z : K37, z ≠ 0 ∧ f s = unitRep a b c r37 * z^2

def covering (d : SquareLabels) : CoveringData where
  S := Descent
  δ := delta
  π := forget
  kernel := kernel
  exactAtS := exactAtDescent
  lifts x h := (forgetRange x).mpr h
  f := d.f
  separates := d.separates
  reduce := d.reduce

theorem oddOfLabels (d : SquareLabels) : ¬ 2 ∣ shaOrder := oddSha (covering d)

theorem shaTwoZeroOfLabels (d : SquareLabels) (x : Sha) (hx : (2:ℕ) • x = 0) : x = 0 := by
  by_contra hn
  exact oddOfLabels d ((shaPrimeDivisor Nat.prime_two).mpr ⟨x,hn,hx⟩)

#print axioms covering
#print axioms oddOfLabels
#print axioms shaTwoZeroOfLabels
end
end FVLT.Curve37.Lift

