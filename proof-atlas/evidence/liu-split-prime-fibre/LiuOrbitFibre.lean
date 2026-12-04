import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! The principal-level and cutoff-sum steps for a fibre in Liu §14.1. -/

open scoped ENNReal

namespace LiuPetersson

/-- Two terms in the same residue block have principal relative finite
matrix in their right-hand class bases. -/
theorem relative_principal_of_residue {G : Type*} [Group G] (J : Subgroup G)
    (k left right₁ right₂ γ₁ γ₂ : G)
    (h₁ : k⁻¹ * (left⁻¹ * γ₁ * right₁) ∈ J)
    (h₂ : k⁻¹ * (left⁻¹ * γ₂ * right₂) ∈ J) :
    right₁⁻¹ * (γ₁⁻¹ * γ₂) * right₂ ∈ J := by
  convert J.mul_mem (J.inv_mem h₁) h₂ using 1
  group

/-- A fibre whose relative elements lie in the basis-fixing subgroup has
cutoff mass at most one. This uses an injection into one orbit, so the
fibre can be infinite. -/
theorem fibre_cutoff_mass_le_one {G X : Type*} [Group G] [MulAction G X]
    (U : Subgroup G) (fibre : Set G) (β : X → ℝ≥0∞) (y : X)
    (hrelative : ∀ g ∈ fibre, ∀ h ∈ fibre, g⁻¹ * h ∈ U)
    (hpartition : ∀ x, (∑' u : U, β ((u.val)⁻¹ • x)) = 1) :
    (∑' γ : fibre, β (γ.val⁻¹ • y)) ≤ 1 := by
  classical
  by_cases hne : fibre.Nonempty
  · obtain ⟨base, hb⟩ := hne
    let toOrbit (γ : fibre) : U := ⟨base⁻¹ * γ.val, hrelative base hb γ.val γ.property⟩
    have hInjective : Function.Injective toOrbit := by
      intro γ δ h
      apply Subtype.ext
      exact mul_left_cancel (congrArg Subtype.val h)
    have hweight (γ : fibre) : β (γ.val⁻¹ • y) =
        β (((toOrbit γ).val)⁻¹ • (base⁻¹ • y)) := by
      congr 1
      rw [← mul_smul]
      congr 1
      change γ.val⁻¹ = (base⁻¹ * γ.val)⁻¹ * base⁻¹
      group
    simp only [hweight]
    calc
      _ ≤ ∑' u : U, β (u.val⁻¹ • (base⁻¹ • y)) :=
        ENNReal.tsum_comp_le_tsum_of_injective hInjective _
      _ = 1 := hpartition _
  · have : IsEmpty fibre := ⟨fun γ ↦ hne ⟨γ.val, γ.property⟩⟩
    simp

end LiuPetersson

#print axioms LiuPetersson.relative_principal_of_residue
#print axioms LiuPetersson.fibre_cutoff_mass_le_one
