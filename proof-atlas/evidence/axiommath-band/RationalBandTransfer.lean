import RationalPredicate
import CrystalBridgeConverse

namespace Ratioque.CrystalBridge

/-- Assuming the exact rational proposition exported by AxiomMath's Statements module,
the FVLT Möbius band has the square-root-scale bound for each character. -/
theorem allChiVCancellation_of_rationalStatement
    (h : DirichletLNonvanishingRightOfHalf) : AllChiVCancellation :=
  allChiVCancellation_of_everyCharacter h

end Ratioque.CrystalBridge

#print axioms Ratioque.CrystalBridge.allChiVCancellation_of_rationalStatement
