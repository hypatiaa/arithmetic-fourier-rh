import ArithmeticFactors37
import Mathlib.GroupTheory.Perm.Cycle.Type
namespace FVLT.Curve37
noncomputable section

theorem smallMultiples {p : ℕ} (i j : Fin p) (Q : E.Point)
    (h : (i.val : ℤ) • P - (j.val : ℤ) • P = p • Q) : i = j := by
  obtain ⟨m,hm⟩ := generator Q
  rw [← hm,sub_eq_add_neg,← sub_zsmul,← natCast_zsmul,← mul_zsmul] at h
  obtain ⟨n,_,hu⟩ := uniqueGeneratorCoordinate (((p : ℤ) * m) • P)
  have e : (i.val : ℤ) - j.val = (p : ℤ) * m := (hu _ h).trans (hu _ rfl).symm
  apply Fin.ext
  rcases lt_trichotomy m 0 with a|a|a
  · have b := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (Int.natCast_nonneg p)
    rw [mul_neg_one] at b
    omega
  · rw [a,mul_zero] at e
    omega
  · have b := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (Int.natCast_nonneg p)
    rw [mul_one] at b
    omega

theorem representatives {p : ℕ} (hp : 0 < p) (Q : E.Point) :
    ∃ i : Fin p, ∃ R : E.Point, Q = (i.val : ℤ) • P + p • R := by
  obtain ⟨m,rfl⟩ := generator Q
  have a : 0 < (p : ℤ) := by exact_mod_cast hp
  have b := Int.emod_nonneg m a.ne'
  have c := Int.emod_lt_of_pos m a
  refine ⟨⟨(m%p).toNat,by omega⟩,(m/p) • P,?_⟩
  simp only [Int.toNat_of_nonneg b,← natCast_zsmul,← mul_zsmul,
    ← add_zsmul,Int.emod_add_mul_ediv]

variable {S : Type*} [AddCommGroup S]

theorem kummerCount {p : ℕ} (hp : 0 < p) (δ : E.Point →+ S)
    (hk : ∀ Q, δ Q = 0 ↔ ∃ R, Q = p • R) : Nat.card (δ.range) = p := by
  let f : Fin p → δ.range := fun i => ⟨δ ((i.val : ℤ) • P),_,rfl⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : δ ((i.val : ℤ) • P) = δ ((j.val : ℤ) • P) := congrArg Subtype.val h
    obtain ⟨Q,hQ⟩ := (hk _).mp ((map_sub δ _ _).trans (sub_eq_zero.mpr e))
    exact smallMultiples i j Q hQ
  have onto : Function.Surjective f := by
    rintro ⟨_,Q,rfl⟩
    obtain ⟨i,R,rfl⟩ := representatives hp Q
    refine ⟨i,Subtype.ext ?_⟩
    change δ _ = δ (_ + _)
    rw [map_add,(hk _).mpr ⟨R,rfl⟩,add_zero]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩),Nat.card_fin]

#print axioms kummerCount
end
end FVLT.Curve37
