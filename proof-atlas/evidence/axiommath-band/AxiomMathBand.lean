import New.Reduction.OneSidedBound
import CrystalBridgeConverse

namespace Ratioque.CrystalBridge

/-- The rational theorem in AxiomMath's ERH project gives the Möbius band bound
for every modulus and character through the FVLT converse. -/
theorem allChiVCancellation_of_axiomMathGRH : AllChiVCancellation :=
  allChiVCancellation_of_everyCharacter New.grh

end Ratioque.CrystalBridge

#print axioms New.grh
#print axioms Ratioque.CrystalBridge.allChiVCancellation_of_axiomMathGRH
