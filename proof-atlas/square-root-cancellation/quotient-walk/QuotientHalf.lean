import QuotientInterior
import QuotientStrip

open Finset QuotientInterior

namespace QuotientHalf

/-- The signed walk on the entire ordered square with just the upper quotient and its half. -/
def halfWalk (B : ℕ) : ℤ :=
  -(∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 B, c a * c b *
    ((coprimeCount (B^2/(a*b)) : ℤ) - coprimeCount (B^2/(a*b)/2)))

/-- Exact difference between the common interior and the single-quotient walk. -/
theorem common_sub_half (B : ℕ) :
    (∑ n ∈ Ioc (interiorLower B) (B^2), c n) - halfWalk B =
      QuotientStrip.shift (Icc 1 B ×ˢ Icc 1 B) (B^2/2) (QuotientStrip.lower B) := by
  have hlo : B ≤ interiorLower B := by
    change B ≤ QuotientStrip.lower B
    rw [QuotientStrip.lower_eq]; omega
  have hhi : interiorLower B ≤ B^2 := by
    by_cases h : 2 ≤ B
    · have : 2*B ≤ B^2 := by nlinarith [Nat.mul_le_mul_right B h]
      change QuotientStrip.lower B ≤ B^2
      rw [QuotientStrip.lower_eq]; omega
    · have : B = 0 ∨ B = 1 := by omega
      rcases this with rfl | rfl <;> decide
  rw [interval_eq_signed_divisor_pairs hlo hhi le_rfl, halfWalk, QuotientStrip.shift, sum_product]
  rw [neg_sub_neg]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [QuotientStrip.half_quotient]
  change c a * c b * (_ - _) - c a * c b * (_ - _) =
    c a * c b * ((coprimeCount (interiorLower B/(a*b)) : ℤ) - coprimeCount (B^2/(a*b)/2))
  ring

/-- On every shell, the true signed common interior differs from the single-quotient walk
by at most a constant depending only on epsilon times B to the power 1+2 epsilon. -/
theorem common_half_bound {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℕ,
      (|(∑ n ∈ Ioc (interiorLower B) (B^2), c n) - halfWalk B| : ℝ) ≤ K*(B:ℝ)^(1+2*e) := by
  obtain ⟨K,hK,h⟩ := QuotientStrip.uniform_shift he
  refine ⟨K,hK,fun B => ?_⟩
  rw [← Int.cast_sub, common_sub_half]
  by_cases hB : 1 ≤ B
  · apply h B hB
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  · have : B = 0 := by omega
    subst B
    simp [QuotientStrip.shift, Real.zero_rpow (show 1+2*e ≠ 0 by linarith)]

end QuotientHalf
