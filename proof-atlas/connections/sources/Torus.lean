import Leading

noncomputable section
namespace FVLT.BSD
open Goldbach

/-- The viewer's target amplitude before smoothing, muting and mixing. -/
def gain (x : ℝ) := (1 + Real.cos x) / 2

/-- The binary envelope at a relative phase retains the signed trace. -/
theorem gainTrace (x : ℝ) (w : ℂ) :
    w * (phase (-x) + phase x) = w * (4 * (gain x : ℂ) - 2) := by
  have h : phase (-x) + phase x = 2 * (Real.cos x : ℂ) := by
    simpa [phase] using centered 0 x
  rw [h]
  unfold gain
  push_cast
  ring

/-- The actual symmetric slice of a triple. The other triples need not be real
    after removal of the common carrier. -/
theorem symmetricTriple (x y : ℝ) :
    phase (x-y) + phase x + phase (x+y) =
      phase x * (1 + 2 * (Real.cos y : ℂ)) := by
  linear_combination centered x y

/-- A binary pair a,b around a common carrier produces a symmetric triple
    at the doubled offsets by taking a², ab, b² once each. -/
theorem torusLift (x y : ℝ) :
    let a := phase (x-y)
    let b := phase (x+y)
    a^2 + a*b + b^2 = phase (2*x) * (1 + 2 * (Real.cos (2*y) : ℂ)) := by
  dsimp only
  rw [pow_two, pow_two, ← phase_add, ← phase_add, ← phase_add,
      show x-y+(x-y) = 2*x-2*y by ring, show x-y+(x+y) = 2*x by ring,
      show x+y+(x+y) = 2*x+2*y by ring]
  exact symmetricTriple _ _

/-- A trace at a good prime gives a degree-three trace once the determinant
    has been supplied. This does not identify any global L-function. -/
theorem squareTrace (a b t p : ℂ) (ht : a+b=t) (hp : a*b=p) :
    a^2 + a*b + b^2 = t^2 - p := by
  rw [← ht, ← hp]
  ring

/-- Opposite signs give exactly the same triple and different local
    polynomials at 1/p. The traces ±2 and determinant 5 are test data. -/
theorem lostSign :
    (2:ℚ)^2 - 5 = (-2:ℚ)^2 - 5 ∧
    (1 - (2:ℚ)/5 + 5*(1/5:ℚ)^2 = 4/5) ∧
    (1 - (-2:ℚ)/5 + 5*(1/5:ℚ)^2 = 8/5) ∧ (4:ℚ)/5 ≠ 8/5 := by
  norm_num

/-- Projecting a binary trajectory to differences alone misses a common
    half turn, even when the product stays fixed. -/
theorem signFlip (a b z : ℂ) :
    (-a)^2 = a^2 ∧ (-a)*(-b) = a*b ∧ (-b)^2 = b^2 ∧
    (1-(-a)*z)*(1-(-b)*z) - (1-a*z)*(1-b*z) = 2*(a+b)*z := by
  refine ⟨by ring, by ring, by ring, by ring⟩
end FVLT.BSD
