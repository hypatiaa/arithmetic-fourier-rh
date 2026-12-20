import OddClass37
namespace FVLT.Curve37
noncomputable section

def indexP (Q : E.Point) : ℤ := (generator Q).choose

theorem indexEq (Q : E.Point) {n : ℤ} (h : n • P = Q) : indexP Q = n :=
  (uniqueGeneratorCoordinate Q).unique (generator Q).choose_spec h

def parity : E.Point →+ ZMod 2 where
  toFun Q := (indexP Q : ZMod 2)
  map_zero' := by rw [indexEq 0 (zero_smul ℤ P),Int.cast_zero]
  map_add' Q R := by
    have t : indexP (Q+R) = indexP Q + indexP R := by
      apply indexEq
      rw [add_zsmul]
      exact congrArg₂ (· + ·) (generator Q).choose_spec (generator R).choose_spec
    rw [t,Int.cast_add]

theorem parityP : parity P = 1 := by
  change (indexP P : ZMod 2) = 1
  rw [indexEq P (one_smul ℤ P),Int.cast_one]

theorem parityDouble (Q : E.Point) : parity (Q+Q) = 0 := by
  rw [map_add,← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

theorem twoCases (Q : E.Point) : (∃ R, Q = R+R) ∨ (∃ R, Q = R+R+P) := by
  obtain ⟨i,R,h⟩ := representatives (by decide : 0 < 2) Q
  fin_cases i
  · exact Or.inl ⟨R,by simpa [two_smul] using h⟩
  · exact Or.inr ⟨R,by simpa [two_smul,add_comm P] using h⟩

theorem parityKernel (Q : E.Point) : parity Q = 0 ↔ ∃ R, Q = (2:ℕ) • R := by
  constructor
  · intro h
    rcases twoCases Q with ⟨R,rfl⟩|⟨R,rfl⟩
    · exact ⟨R,by rw [two_smul]⟩
    · simp [map_add parity (R+R) P,parityDouble,parityP] at h
  · rintro ⟨R,rfl⟩
    rw [two_smul,parityDouble]

theorem paritySize : Nat.card parity.range = 2 :=
  kummerCount (by decide : 0 < 2) parity parityKernel

theorem parityReal (Q : E.Point) : parity Q = 0 ↔ 0 < classValue high Q := by
  rw [parityKernel]
  constructor
  · rintro ⟨R,rfl⟩
    rw [two_smul]
    exact doublePositive R
  · intro h
    rcases twoCases Q with ⟨R,rfl⟩|⟨R,rfl⟩
    · exact ⟨R,by rw [two_smul]⟩
    obtain ⟨z,hz⟩ := oddClass high rootSpec.2.2.1 R
    have hi : high ∈ Set.Ioo ((4:ℝ)/5) (9/10) := roots.2.2.choose_spec.1
    rw [hz] at h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith [hi.1]) (sq_nonneg z)) h).elim

theorem cubicTest {F : Type*} [Field F] [CharZero F] (r : F)
    (hr : 4*r^3-4*r+1 = 0) (ι : F →+* ℝ) (hi : ι r = high) (Q : E.Point) :
    parity Q = 0 ↔ ∃ z : F, classValue r Q = z^2 := by
  constructor
  · intro h
    obtain ⟨R,rfl⟩ := (parityKernel Q).mp h
    rw [two_smul]
    exact doubleClass r hr R
  · rintro ⟨z,e⟩
    apply (parityReal Q).mpr
    have t : ι (classValue r Q) = classValue high Q := by
      by_cases q : Q = 0 <;> simp [classValue,q,hi]
    rw [e,map_pow] at t
    exact lt_of_le_of_ne (by rw [← t]; exact sq_nonneg _) (classNe high rootSpec.2.2.1 Q).symm

#print axioms cubicTest
#print axioms paritySize
end
end FVLT.Curve37
