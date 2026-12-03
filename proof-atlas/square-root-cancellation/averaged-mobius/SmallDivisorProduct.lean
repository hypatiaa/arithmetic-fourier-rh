import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite bound for the small divisor products after iterated dyadic averaging.
The analytic decay of the kernel is passed in explicitly. -/

open scoped BigOperators

namespace MobiusBand

/-- The small-product terms fit within the displayed harmonic budget when
the averaged kernel has power decay. The weights may have either sign. -/
theorem small_divisor_product_bound (B K m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (F : ℕ → ℕ → ℝ) (hF : ∀ a b, a * b ≤ K → |F a b| ≤ C * ((a * b : ℕ) : ℝ) ^ m) :
    |∑ a ∈ Finset.Icc 1 B,
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b ↦ a * b ≤ K), F a b| ≤
      ∑ a ∈ Finset.Icc 1 B, C * (K : ℝ) ^ (m + 1) / a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  have ha₁ : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have ha₀ : 0 < a := Nat.pos_of_ne_zero (by omega)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha₀
  let small := (Finset.Icc 1 B).filter (fun b ↦ a * b ≤ K)
  have hsub : small ⊆ Finset.Icc 1 (K / a) := by
    intro b hb
    obtain ⟨hb, hprod⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1,
      (Nat.le_div_iff_mul_le ha₀).mpr (by simpa [Nat.mul_comm] using hprod)⟩
  have hcard : (Finset.Icc 1 (K / a)).card = K / a := by simp [Nat.card_Icc]
  have hdiv : ((K / a : ℕ) : ℝ) ≤ (K : ℝ) / a := by
    apply (le_div_iff₀ haR).mpr
    exact_mod_cast (Nat.div_mul_le_self K a)
  calc
    |∑ b ∈ small, F a b| ≤ ∑ b ∈ small, |F a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ small, C * (K : ℝ) ^ m := by
      apply Finset.sum_le_sum
      intro b hb
      have hp : a * b ≤ K := (Finset.mem_filter.mp hb).2
      exact (hF a b hp).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp) _) hC)
    _ ≤ ∑ _b ∈ Finset.Icc 1 (K / a), C * (K : ℝ) ^ m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ((K / a : ℕ) : ℝ) * (C * (K : ℝ) ^ m) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ (K : ℝ) / a * (C * (K : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = C * (K : ℝ) ^ (m + 1) / a := by rw [pow_succ]; ring

end MobiusBand

#print axioms MobiusBand.small_divisor_product_bound
