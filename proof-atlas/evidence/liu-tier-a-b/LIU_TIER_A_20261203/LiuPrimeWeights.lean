import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

namespace LiuTierA

/-- Local degrees are distributed over the embeddings of a rational prime.
The total finite-place cost of a prime-indexed charge is at most its
original prime budget when each fiber has weight at most one. -/
theorem weighted_prime_charge_le
    {Place : Type*} [Fintype Place] (prime : Place → ℕ) (weight : Place → ℝ)
    (charge : ℕ → ℝ) (hCharge : ∀ p, 0 ≤ charge p)
    (hFiber : ∀ p, (∑ κ ∈ Finset.univ.filter (fun κ => prime κ = p), weight κ) ≤ 1)
    {δ : ℝ} (hBudget : ∀ U : Finset ℕ, (∑ p ∈ U, charge p * Real.log p) ≤ δ) :
    (∑ κ, weight κ * (charge (prime κ) * Real.log (prime κ))) ≤ δ := by
  classical
  let U := Finset.univ.image prime
  have hMap : ∀ κ ∈ (Finset.univ : Finset Place), prime κ ∈ U :=
    fun κ hκ => Finset.mem_image_of_mem prime hκ
  calc
    _ = ∑ p ∈ U, ∑ κ ∈ Finset.univ.filter (fun κ => prime κ = p),
        weight κ * (charge (prime κ) * Real.log (prime κ)) :=
      (Finset.sum_fiberwise_of_maps_to hMap _).symm
    _ = ∑ p ∈ U, (∑ κ ∈ Finset.univ.filter (fun κ => prime κ = p), weight κ) *
        (charge p * Real.log p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun κ hκ => ?_
      rw [(Finset.mem_filter.mp hκ).2]
    _ ≤ ∑ p ∈ U, charge p * Real.log p :=
      Finset.sum_le_sum fun p _ => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hFiber p)
          (mul_nonneg (hCharge p) (Real.log_natCast_nonneg p))
    _ ≤ δ := hBudget U

/-- Convert the normalized valuation bound in the tuple certificate to a
lower bound for the logarithmic absolute value at a coefficient place. -/
theorem log_det_charge {p : ℕ} {valuation charge value : ℝ}
    (hc : valuation ≤ charge) (hvalue : value = -valuation * Real.log p) :
    -(charge * Real.log p) ≤ value := by
  rw [hvalue, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg p))

end LiuTierA

#print axioms LiuTierA.weighted_prime_charge_le
#print axioms LiuTierA.log_det_charge
