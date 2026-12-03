import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic

/-!
# The least-valuation column operations of Liu §22.3

A valuation ring suffices, so the argument also applies after extending
the finite local coefficient ring. The rows are the actual coordinates
or successive covectors to be cleared.
-/

open scoped BigOperators Matrix

namespace LiuCompletion

private theorem exists_dvd_row
    {R J : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    (x : J → R) (s : Finset J) (hs : s.Nonempty) :
    ∃ j ∈ s, ∀ k ∈ s, x j ∣ x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases h : s.Nonempty
    · obtain ⟨j, hj, hjMin⟩ := ih h
      rcases ValuationRing.dvd_total (x a) (x j) with haj | hja
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact dvd_refl _
        · exact haj.trans (hjMin k hk)
      · refine ⟨j, Finset.mem_insert_of_mem hj, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hja
        · exact hjMin k hk
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      refine ⟨a, by simp, ?_⟩
      intro k hk
      have hka : k = a := by simpa using hk
      subst k
      exact dvd_refl _

/-- Clear one row using an integral column map with nonzero determinant
dividing the required row divisor. A zero row takes the identity map. -/
theorem clear_one_row
    {R J : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Fintype J] [DecidableEq J] (x : J → R) (d : R) (hd : d ≠ 0) :
    ∃ C : Matrix J J R, C.det ≠ 0 ∧ C.det ∣ d ∧ ∀ k, d ∣ (x ᵥ* C) k := by
  classical
  by_cases hx : x = 0
  · subst x
    exact ⟨1, by simp, by simp, fun k => by simp⟩
  have hn : (Finset.univ : Finset J).Nonempty := by
    by_contra hh
    apply hx
    funext k
    exact (hh ⟨k, Finset.mem_univ k⟩).elim
  obtain ⟨j, _, hj⟩ := exists_dvd_row x Finset.univ hn
  choose q hq using (fun k => hj k (Finset.mem_univ k))
  let coeff (k : J) := if k = j then d else -(q k)
  let C := (1 : Matrix J J R).updateRow j coeff
  have hsum : (∑ k : J, coeff k • (1 : Matrix J J R) k) = coeff := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, Matrix.one_apply, mul_ite]
  have hdet : C.det = d := by
    dsimp only [C]
    rw [← hsum, Matrix.det_updateRow_sum]
    simp [coeff]
  refine ⟨C, by simpa only [hdet] using hd, by simp [hdet], ?_⟩
  have hentry (i k : J) : C i k =
      (1 : Matrix J J R) i k +
        if i = j then coeff k - (1 : Matrix J J R) j k else 0 := by
    by_cases hi : i = j
    · subst i
      simp [C]
    · simp [C, Matrix.updateRow_apply, hi]
  intro k
  have hmul : (x ᵥ* C) k =
      x k + x j * (coeff k - (1 : Matrix J J R) j k) := by
    simp [Matrix.vecMul, dotProduct, hentry, mul_add, Finset.sum_add_distrib,
      Matrix.one_apply, mul_ite]
  rw [hmul]
  by_cases hk : k = j
  · subst k
    refine ⟨x j, ?_⟩
    simp [coeff]
    ring
  · have hzero : x k + x j * (coeff k - (1 : Matrix J J R) j k) = 0 := by
      rw [hq k]
      simp [coeff, hk, Ne.symm hk]
    rw [hzero]
    exact dvd_zero _

/-- Clear a finite set of constrained rows by the same column matrix.
The determinant divides the product of all the row divisors. This gives
the required valuation bound at a coefficient place. -/
theorem clear_finite_rows
    {R I J : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Fintype J] [DecidableEq J] (A : Matrix I J R)
    (s : Finset I) (d : I → R) (hd : ∀ i ∈ s, d i ≠ 0) :
    ∃ C : Matrix J J R, C.det ≠ 0 ∧ C.det ∣ (∏ i ∈ s, d i) ∧
      ∀ i ∈ s, ∀ k, d i ∣ (A * C) i k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hC, hCd, hCs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    obtain ⟨E, hE, hEd, hEs⟩ := clear_one_row ((A * C) i) (d i)
      (hd i (Finset.mem_insert_self _ _))
    refine ⟨C * E, by rw [Matrix.det_mul]; exact mul_ne_zero hC hE, ?_, ?_⟩
    · rw [Matrix.det_mul, Finset.prod_insert hi]
      exact mul_comm (d i) _ ▸ mul_dvd_mul hCd hEd
    · intro j hj k
      rw [← Matrix.mul_assoc]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · change d j ∣ (((A * C) j) ᵥ* E) k
        exact hEs k
      · rw [Matrix.mul_apply]
        exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (hCs j hj l) _

/-- The same matrix satisfies the sum of row valuation costs for every
nonnegative additive valuation on nonzero ring elements. -/
theorem clear_finite_rows_with_cost
    {R I J : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Fintype J] [DecidableEq J] (A : Matrix I J R)
    (s : Finset I) (d : I → R) (hd : ∀ i ∈ s, d i ≠ 0)
    (v : R → ℝ) (hv₁ : v 1 = 0) (hv₀ : ∀ x, x ≠ 0 → 0 ≤ v x)
    (hv_mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) :
    ∃ C : Matrix J J R, C.det ≠ 0 ∧ v C.det ≤ (∑ i ∈ s, v (d i)) ∧
      ∀ i ∈ s, ∀ k, d i ∣ (A * C) i k := by
  classical
  obtain ⟨C, hC, hDiv, hRows⟩ := clear_finite_rows A s d hd
  refine ⟨C, hC, ?_, hRows⟩
  obtain ⟨a, ha⟩ := hDiv
  have hProd : (∏ i ∈ s, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hd
  have ha₀ : a ≠ 0 := by
    intro ha'
    apply hProd
    simp [ha, ha']
  have hvProd (t : Finset I) (ht : ∀ i ∈ t, d i ≠ 0) :
      v (∏ i ∈ t, d i) = ∑ i ∈ t, v (d i) := by
    induction t using Finset.induction_on with
    | empty => simpa using hv₁
    | @insert i t hi ih =>
      have hsub : ∀ j ∈ t, d j ≠ 0 := fun j hj => ht j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        hv_mul _ _ (ht i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hsub),
        ih hsub]
  rw [← hvProd s hd, ha, hv_mul _ _ hC ha₀]
  exact le_add_of_nonneg_right (hv₀ a ha₀)

end LiuCompletion

#print axioms LiuCompletion.clear_one_row
#print axioms LiuCompletion.clear_finite_rows
#print axioms LiuCompletion.clear_finite_rows_with_cost
