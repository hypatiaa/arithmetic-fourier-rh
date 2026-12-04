import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! The algebraic-integer step of the rational orbit separation in Liu §14.1. -/

open scoped NumberField BigOperators

namespace LiuPetersson

/-- An algebraic integer with every complex embedding strictly below one in
absolute value vanishes. The product is the norm of an actual algebraic integer. -/
theorem ringOfIntegers_eq_zero_of_all_embeddings_lt_one {K : Type*}
    [Field K] [NumberField K] (a : 𝓞 K)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (a : K)‖ < 1) : a = 0 := by
  classical
  by_contra ha
  have hK : (a : K) ≠ 0 := by exact_mod_cast ha
  have hz : Algebra.norm ℤ a ≠ 0 := by
    intro hz
    have hq := Algebra.coe_norm_int a
    rw [hz, Int.cast_zero] at hq
    exact (Algebra.norm_ne_zero_iff.mpr hK) hq.symm
  have hintegral : 1 ≤ ‖(Algebra.norm ℤ a : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz
  have hp : (Algebra.norm ℤ a : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (a : K) := by
    rw [← Algebra.norm_eq_prod_embeddings]
    simpa using congrArg (algebraMap ℚ ℂ) (Algebra.coe_norm_int a)
  let σ₀ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hs : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).Nonempty := ⟨σ₀, Finset.mem_univ _⟩
  rw [hp, norm_prod] at hintegral
  apply (not_lt_of_ge hintegral)
  have ht := Finset.prod_lt_prod_of_nonempty₀
    (f := fun σ : K →ₐ[ℚ] ℂ ↦ ‖σ (a : K)‖) (g := fun _ ↦ (1 : ℝ))
    (fun σ _ ↦ norm_pos_iff.mpr ((map_ne_zero σ).mpr hK)) (fun σ _ ↦ h σ) hs
  simpa using ht

/-- If the normalized proximity estimate is below one at every embedding,
then the two integral pairings are identical. -/
theorem integral_pairing_eq_of_small_difference {K : Type*} [Field K] [NumberField K]
    (a b : 𝓞 K) {N BR d : ℝ} (hN : 0 < N) (hBR : 0 < BR)
    (hd : d < (N * BR)⁻¹)
    (hclose : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ((a - b : 𝓞 K) : K)‖ ≤ N * BR * d) : a = b := by
  apply sub_eq_zero.mp
  apply ringOfIntegers_eq_zero_of_all_embeddings_lt_one
  intro σ
  refine (hclose σ).trans_lt ?_
  have hpos : 0 < N * BR := mul_pos hN hBR
  have hlt := mul_lt_mul_of_pos_left hd hpos
  rwa [mul_inv_cancel₀ hpos.ne'] at hlt

end LiuPetersson

#print axioms LiuPetersson.ringOfIntegers_eq_zero_of_all_embeddings_lt_one
#print axioms LiuPetersson.integral_pairing_eq_of_small_difference
