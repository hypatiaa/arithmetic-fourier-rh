import Statements
import CrystalBridge

namespace Ratioque.CrystalBridge

/-- Both sources use Mathlib's Dirichlet L-function and omit the principal
pole at the same point. Their zero-free predicates are definitionally equal. -/
theorem axiomMath_rationalPredicate :
    DirichletLNonvanishingRightOfHalf = EveryCharacter := rfl

end Ratioque.CrystalBridge

#print axioms Ratioque.CrystalBridge.axiomMath_rationalPredicate
