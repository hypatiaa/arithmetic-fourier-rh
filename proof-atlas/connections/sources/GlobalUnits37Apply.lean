import GlobalUnits37
import CubicField37
import RealCover37
namespace FVLT.Curve37.Two
open NumberField
noncomputable section

/-- Every unit of the actual cubic field has one of the eight candidate square classes. -/
theorem unitsEight37 (u : (𝓞 K37)ˣ) :
    ∃ a b c : Bool, ∃ z : K37, z ≠ 0 ∧ (u.val : K37) = unitRep a b c r37 * z^2 := by
  obtain ⟨lo,hl⟩ := emb37 low rootSpec.1
  obtain ⟨mi,hm⟩ := emb37 mid rootSpec.2.1
  obtain ⟨hi,hh⟩ := emb37 high rootSpec.2.2.1
  exact globalUnits37 degree37 r37 root37 lo mi hi hl hm hh u

/-- Reduction to the real labels, assuming only unit-times-square and the real equations.
The existence and local properties of the covering map are separate obligations. -/
theorem reduceUnitReal (A : K37)
    (hu : ∃ u : (𝓞 K37)ˣ, ∃ z : K37, z ≠ 0 ∧ A = (u.val : K37) * z^2)
    (ha : ∃ x : ℝ, 0 < cubic x ∧ ∀ σ : K37 →+* ℝ, ∃ w : ℝ, x - σ r37 = σ A * w^2) :
    ∃ a b c : Bool, realAllowed a b c ∧ ∃ z : K37, z ≠ 0 ∧ A = unitRep a b c r37 * z^2 := by
  obtain ⟨u,z,hz,hA⟩ := hu
  obtain ⟨a,b,c,y,hy,he⟩ := unitsEight37 u
  have eq : A = unitRep a b c r37 * (y*z)^2 := by rw [hA,he,mul_pow,mul_assoc]
  refine ⟨a,b,c,(realSquareTest a b c).mp ?_,y*z,mul_ne_zero hy hz,eq⟩
  obtain ⟨x,hx,H⟩ := ha
  refine ⟨x,hx,?_⟩
  intro t ht
  obtain ⟨σ,hσ⟩ := emb37 t ht
  obtain ⟨w,hw⟩ := H σ
  have rep : σ (unitRep a b c r37) = unitRep a b c t := by
    simp [unitRep,V,U,map_ofNat,hσ,apply_ite σ]
  refine ⟨σ (y*z) * w,?_⟩
  rw [hσ,eq,map_mul,rep,map_pow] at hw
  rw [hw,mul_pow,mul_assoc]

#print axioms unitsEight37
#print axioms reduceUnitReal
#check reduceUnitReal
end
end FVLT.Curve37.Two
