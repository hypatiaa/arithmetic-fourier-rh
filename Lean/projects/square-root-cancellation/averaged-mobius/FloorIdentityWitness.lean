import SquarefreeBlockCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

open Finset

namespace FareyGramObstruction

/-- The first `2 * s₂ N + 1` squarefree entries of the quotient-one block, in increasing order. -/
noncomputable def positiveIndices (N : ℕ) : Finset ℕ :=
  ((S₁ N).sort.take (2 * s₂ N + 1)).toFinset

theorem positiveIndices_subset (N : ℕ) : positiveIndices N ⊆ S₁ N := by
  intro d hd
  exact (Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hd))

theorem positiveIndices_card {N : ℕ} (h : 2 * s₂ N + 1 ≤ s₁ N) :
    (positiveIndices N).card = 2 * s₂ N + 1 := by
  rw [positiveIndices, List.toFinset_card_of_nodup ((S₁ N).sort_nodup _).take,
    List.length_take, Finset.length_sort]
  exact min_eq_left h

private theorem positiveIndices_quotient {N d : ℕ} (hd : d ∈ positiveIndices N) :
    N / d = 1 :=
  (mem_I₁_iff N d).1 (mem_filter.1 (positiveIndices_subset N hd)).1

private theorem negativeIndices_quotient {N d : ℕ} (hd : d ∈ S₂ N) :
    N / d = 2 :=
  (mem_I₂_iff N d).1 (mem_filter.1 hd).1

theorem positiveIndices_disjoint_negative (N : ℕ) : Disjoint (positiveIndices N) (S₂ N) := by
  refine Finset.disjoint_left.2 fun d hp hn ↦ ?_
  have h1 := positiveIndices_quotient hp
  have h2 := negativeIndices_quotient hn
  omega

/-- Bounded coefficients with a prescribed floor sum. -/
noncomputable def floorWitness (N d : ℕ) : ℤ :=
  if d ∈ positiveIndices N then 1 else if d ∈ S₂ N then -1 else 0

theorem floorWitness_support {N d : ℕ} (h : floorWitness N d ≠ 0) :
    (Squarefree d ∧ N / d = 1) ∨ (Squarefree d ∧ N / d = 2) := by
  by_cases hp : d ∈ positiveIndices N
  · exact Or.inl ⟨(mem_filter.1 (positiveIndices_subset N hp)).2, positiveIndices_quotient hp⟩
  · by_cases hn : d ∈ S₂ N
    · exact Or.inr ⟨(mem_filter.1 hn).2, negativeIndices_quotient hn⟩
    · exact (h (by simp [floorWitness, hp, hn])).elim

theorem floorWitness_squarefree {N d : ℕ} (h : floorWitness N d ≠ 0) : Squarefree d :=
  (floorWitness_support h).elim And.left And.left

theorem floorWitness_mem_blocks {N d : ℕ} (h : floorWitness N d ≠ 0) :
    d ∈ I₁ N ∨ d ∈ I₂ N :=
  (floorWitness_support h).elim
    (fun h₁ ↦ Or.inl ((mem_I₁_iff N d).2 h₁.2))
    (fun h₂ ↦ Or.inr ((mem_I₂_iff N d).2 h₂.2))

theorem abs_floorWitness_le_one (N d : ℕ) : |floorWitness N d| ≤ 1 := by
  unfold floorWitness
  split <;> norm_num
  split <;> norm_num

private theorem positiveIndices_subset_range (N : ℕ) : positiveIndices N ⊆ Icc 1 N := by
  intro d hd
  have h := mem_Ioc.1 (mem_filter.1 (positiveIndices_subset N hd)).1
  exact mem_Icc.2 ⟨by omega, h.2⟩

private theorem negativeIndices_subset_range (N : ℕ) : S₂ N ⊆ Icc 1 N := by
  intro d hd
  have h := mem_Ioc.1 (mem_filter.1 hd).1
  exact mem_Icc.2 ⟨by omega, by omega⟩

/-- Group the exact column sum by its two occupied floor quotients. -/
theorem floorWitness_column_sum {R : Type*} [CommRing R] {N : ℕ}
    (h : 2 * s₂ N + 1 ≤ s₁ N) (U : ℕ → R) :
    (∑ d ∈ Icc 1 N, (floorWitness N d : R) * U (N / d)) =
      (s₂ N : R) * (2 * U 1 - U 2) + U 1 := by
  have hterm (d : ℕ) :
      (floorWitness N d : R) * U (N / d) =
      (if d ∈ positiveIndices N then U 1 else 0) - if d ∈ S₂ N then U 2 else 0 := by
    by_cases hp : d ∈ positiveIndices N
    · have hn : d ∉ S₂ N := Finset.disjoint_left.1 (positiveIndices_disjoint_negative N) hp
      simp [floorWitness, hp, hn, positiveIndices_quotient hp]
    · by_cases hn : d ∈ S₂ N
      · simp [floorWitness, hp, hn, negativeIndices_quotient hn]
      · simp [floorWitness, hp, hn]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
  rw [inter_eq_right.2 (positiveIndices_subset_range N), inter_eq_right.2 (negativeIndices_subset_range N),
    Finset.sum_const, Finset.sum_const, positiveIndices_card h]
  change (2 * s₂ N + 1) • U 1 - s₂ N • U 2 = _
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem floorWitness_floor_sum {N : ℕ} (h : 2 * s₂ N + 1 ≤ s₁ N) :
    (∑ d ∈ Icc 1 N, floorWitness N d * (N / d : ℕ)) = 1 := by
  simpa using (floorWitness_column_sum h (fun j ↦ (j : ℤ)))

end FareyGramObstruction

#print axioms FareyGramObstruction.positiveIndices_subset
#print axioms FareyGramObstruction.positiveIndices_card
#print axioms FareyGramObstruction.positiveIndices_disjoint_negative
#print axioms FareyGramObstruction.floorWitness_support
#print axioms FareyGramObstruction.floorWitness_squarefree
#print axioms FareyGramObstruction.floorWitness_mem_blocks
#print axioms FareyGramObstruction.abs_floorWitness_le_one
#print axioms FareyGramObstruction.floorWitness_column_sum
#print axioms FareyGramObstruction.floorWitness_floor_sum
