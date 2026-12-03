import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-! The local torsion-free assertion in Liu Lemma 6.1.  The geometric sum
at prime order allows one determinant argument for all matrix sizes. -/

open scoped BigOperators

noncomputable section

namespace LiuPetersson

section MatrixSums

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private theorem pow_one_add_smul (s : R) (A : Matrix ι ι R) (m : ℕ) :
    ∃ B : Matrix ι ι R, (1 + s • A) ^ m = 1 + (s * (m : R)) • A + (s * s) • B := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + (m : R) • (A * A) + s • (B * A), ?_⟩
    rw [pow_succ, hB, Nat.cast_succ]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The sum of `m` powers of `1 + sA`, modulo the scalar `s²`. -/
theorem geom_sum_one_add_smul (s : R) (A : Matrix ι ι R) (m : ℕ) :
    ∃ B : Matrix ι ι R, (∑ k ∈ Finset.range m, (1 + s • A) ^ k) =
      (m : R) • 1 + (s * (m.choose 2 : R)) • A + (s * s) • B := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨C, hC⟩ := pow_one_add_smul s A m
    refine ⟨B + C, ?_⟩
    rw [Finset.sum_range_succ, hB, hC, Nat.cast_succ,
      show (m + 1).choose 2 = m + m.choose 2 by
        rw [Nat.choose_succ_succ, Nat.choose_one_right], Nat.cast_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem right_eq_zero_of_matrix_mul_eq_zero [IsDomain R]
    (B C : Matrix ι ι R) (hB : B.det ≠ 0) (h : B * C = 0) : C = 0 := by
  have hh := congrArg (fun x ↦ B.adjugate * x) h
  rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul, mul_zero] at hh
  exact (smul_eq_zero.mp hh).resolve_left hB

end MatrixSums

section Padic

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev matrixReduction : Matrix ι ι ℤ_[p] →+* Matrix ι ι (ZMod p) :=
  (PadicInt.toZMod : ℤ_[p] →+* ZMod p).mapMatrix

private theorem principal_iff_exists_smul (U : Matrix ι ι ℤ_[p]) :
    matrixReduction U = 1 ↔ ∃ A : Matrix ι ι ℤ_[p], U = 1 + (p : ℤ_[p]) • A := by
  constructor
  · intro h
    have hdvd (i j : ι) : (p : ℤ_[p]) ∣ (U - 1) i j := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker]
      have hzero : matrixReduction (U - 1) = 0 := by rw [map_sub, h, map_one, sub_self]
      exact congrFun (congrFun hzero i) j
    choose A hA using hdvd
    refine ⟨A, ?_⟩
    have hsub : U - 1 = (p : ℤ_[p]) • A := by
      apply Matrix.ext
      intro i j
      exact hA i j
    exact eq_add_of_sub_eq' hsub
  · rintro ⟨A, rfl⟩
    ext i j
    change PadicInt.toZMod ((1 + (p : ℤ_[p]) • A) i j) = (1 : Matrix ι ι (ZMod p)) i j
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]

private theorem det_ne_zero_of_reduction (B : Matrix ι ι ℤ_[p]) {c : ZMod p}
    (hc : c ≠ 0) (hB : matrixReduction B = c • 1) : B.det ≠ 0 := by
  intro h
  have hdet : (matrixReduction B).det ≠ 0 := by
    rw [hB, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hc
  apply hdet
  change ((PadicInt.toZMod : ℤ_[p] →+* ZMod p).mapMatrix B).det = 0
  rw [← RingHom.map_det, h, map_zero]

/-- A principal matrix of prime order is trivial at an odd prime.
For exponent `p` the geometric sum is `p(1+pB)`; for a different prime
its reduction is a nonzero scalar matrix. -/
theorem principal_matrix_prime_power_eq_one {q : ℕ} (hq : q.Prime) (hpodd : 2 < p)
    (U : Matrix ι ι ℤ_[p]) (hU : matrixReduction U = 1) (hpow : U ^ q = 1) : U = 1 := by
  obtain ⟨A, hA⟩ := (principal_iff_exists_smul U).mp hU
  let S := ∑ k ∈ Finset.range q, U ^ k
  have hkill : S * (U - 1) = 0 := by
    dsimp [S]
    rw [geom_sum_mul, hpow, sub_self]
  obtain ⟨B, hB⟩ := geom_sum_one_add_smul (p : ℤ_[p]) A q
  have hS : S = (q : ℤ_[p]) • 1 +
      ((p : ℤ_[p]) * (q.choose 2 : ℤ_[p])) • A + ((p : ℤ_[p]) * p) • B := by
    dsimp [S]
    rw [hA, hB]
  by_cases hqp : q = p
  · subst q
    obtain ⟨m, hm⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hpodd
    let P : Matrix ι ι ℤ_[p] := 1 + (p : ℤ_[p]) • ((m : ℤ_[p]) • A + B)
    have hSP : S = (p : ℤ_[p]) • P := by
      rw [hS, hm, Nat.cast_mul]
      dsimp [P]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hred : matrixReduction P = 1 := (principal_iff_exists_smul P).mpr ⟨_, rfl⟩
    have hdet : P.det ≠ 0 := det_ne_zero_of_reduction P one_ne_zero (by simpa using hred)
    have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [hSP, Matrix.smul_mul] at hkill
    exact sub_eq_zero.mp (right_eq_zero_of_matrix_mul_eq_zero P _ hdet
      ((smul_eq_zero.mp hkill).resolve_left hp0))
  · have hq₀ : (q : ZMod p) ≠ 0 := by
      intro h
      have hdiv := (ZMod.natCast_eq_zero_iff q p).mp h
      exact hqp ((hq.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hdiv)
    have hred : matrixReduction S = (q : ZMod p) • 1 := by
      rw [hS]
      ext i j
      change PadicInt.toZMod
        (((q : ℤ_[p]) • (1 : Matrix ι ι ℤ_[p]) +
         ((p : ℤ_[p]) * (q.choose 2 : ℤ_[p])) • A + ((p : ℤ_[p]) * p) • B) i j) = _
      by_cases hij : i = j <;> simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hij]
    exact sub_eq_zero.mp (right_eq_zero_of_matrix_mul_eq_zero S _
      (det_ne_zero_of_reduction S hq₀ hred) hkill)

/-- The kernel at a degree-one odd split prime has no nontrivial finite
order element. No compactness assumption is needed for this local result. -/
theorem principal_padic_matrix_unit_eq_one_of_finite_order (hpodd : 2 < p)
    (U : (Matrix ι ι ℤ_[p])ˣ) (hU : matrixReduction (U : Matrix ι ι ℤ_[p]) = 1)
    (hfin : IsOfFinOrder U) : U = 1 := by
  by_contra hne
  have ho : orderOf U ≠ 0 := (orderOf_pos_iff.mpr hfin).ne'
  have ho₁ : orderOf U ≠ 1 := fun h ↦ hne (orderOf_eq_one_iff.mp h)
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd ho₁
  let V := U ^ (orderOf U / q)
  have hV : orderOf V = q := orderOf_pow_orderOf_div ho hdiv
  have hVpow : (V : Matrix ι ι ℤ_[p]) ^ q = 1 := by
    have h := pow_orderOf_eq_one V
    rw [hV] at h
    exact congrArg Units.val h
  have hVred : matrixReduction (V : Matrix ι ι ℤ_[p]) = 1 := by
    change matrixReduction ((U : Matrix ι ι ℤ_[p]) ^ (orderOf U / q)) = 1
    rw [map_pow, hU, one_pow]
  have hV₁ : V = 1 := Units.ext (principal_matrix_prime_power_eq_one hq hpodd _ hVred hVpow)
  rw [hV₁, orderOf_one] at hV
  exact hq.ne_one hV.symm

end Padic

end LiuPetersson

#print axioms LiuPetersson.geom_sum_one_add_smul
#print axioms LiuPetersson.principal_matrix_prime_power_eq_one
#print axioms LiuPetersson.principal_padic_matrix_unit_eq_one_of_finite_order
