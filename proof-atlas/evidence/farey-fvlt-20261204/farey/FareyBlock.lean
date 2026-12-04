import CompositeTwists

namespace FareyComposite
open Finset
open scoped Classical
noncomputable section

/-- The FAR-25 anchor normalization on any finite denominator block up to N. -/
theorem block_eq_odd_sectors (N : ℕ) (block : Finset ℕ+)
    (hN : ∀ q ∈ block, (q : ℕ) ≤ N) :
    ∑ q ∈ block, ((q : ℕ) : ℝ)⁻¹ *
      ∑ a : (ZMod (q : ℕ))ˣ, ‖rankError N a‖ ^ 2 =
    ∑ q ∈ block, (((q : ℕ).totient : ℝ) / (q : ℕ)) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q : ℕ))).filter DirichletCharacter.Odd,
        ‖∑ g ∈ (q : ℕ).divisors, sectorAmplitude N g χ‖ ^ 2 := by
  apply sum_congr rfl
  intro q hq
  rw [← jointEnergy_eq_odd_sectors N (hN q hq), jointEnergy]
  have ht : ((q : ℕ).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr q.property).ne'
  field_simp

end
end FareyComposite
