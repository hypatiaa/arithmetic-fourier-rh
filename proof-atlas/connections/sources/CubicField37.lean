import RealCover37
import Mathlib
open Polynomial IntermediateField
namespace FVLT.Curve37.Two
noncomputable section
set_option maxHeartbeats 1600000
def g37 : ℤ[X] := Polynomial.X^3 + (C (-4)*Polynomial.X + C 2)
theorem gSmall : (C (-4 : ℤ)*Polynomial.X + C 2).degree < (↑(3 : ℕ) : WithBot ℕ) := by
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · rw [degree_mul, degree_C (by norm_num), degree_X]
    decide
  · exact lt_of_le_of_lt degree_C_le (by decide)
theorem gMonic : g37.Monic := monic_X_pow_add gSmall
theorem gDegree : g37.degree = (3 : ℕ) := by
  unfold g37
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact gSmall),degree_X_pow]
theorem gIrred : Irreducible g37 := by
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2:ℤ)})
  · exact (Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0)).mpr (by norm_num)
  · rw [gMonic.leadingCoeff,Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [gDegree] at hn
    have hh : n < 3 := by exact_mod_cast hn
    interval_cases n <;> norm_num [Ideal.mem_span_singleton,g37,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
  · rw [gDegree]; norm_num
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [g37,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
  · exact gMonic.isPrimitive

theorem gRoot {F : Type} [Field F] [CharZero F] (r : F) (hr : 4*r^3-4*r+1=0) :
    aeval (2*r) (g37.map (Int.castRingHom ℚ)) = 0 := by
  simp only [g37,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,map_add,map_mul,map_pow,aeval_X,aeval_C]
  norm_num
  linear_combination 2*hr
theorem gMin {F : Type} [Field F] [CharZero F] (r : F) (hr : 4*r^3-4*r+1=0) :
    minpoly ℚ (2*r) = g37.map (Int.castRingHom ℚ) :=
  (minpoly.eq_of_irreducible_of_monic
    ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast gMonic.isPrimitive).mp gIrred)
    (gRoot r hr) (gMonic.map _)).symm

theorem tInt : IsIntegral ℚ (2*high) :=
  ⟨_,gMonic.map _,gRoot high rootSpec.2.2.1⟩
theorem fieldEq : K37 = ℚ⟮2*high⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    have h : 2*high ∈ ℚ⟮2*high⟯ := mem_adjoin_simple_self _ _
    simpa using (ℚ⟮2*high⟯).div_mem h (IntermediateField.natCast_mem _ 2)
  · rw [adjoin_simple_le_iff]
    exact K37.mul_mem (by norm_num) (mem_adjoin_simple_self _ _)
instance field37 : NumberField K37 := by
  rw [fieldEq]
  let :=  IntermediateField.adjoin.finiteDimensional tInt
  exact NumberField.mk
theorem degree37 : Module.finrank ℚ K37 = 3 := by
  rw [fieldEq, IntermediateField.adjoin.finrank tInt,gMin high rootSpec.2.2.1,
    gMonic.natDegree_map, natDegree_eq_of_degree_eq_some gDegree]

theorem emb37 (y : ℝ) (hy : 4*y^3-4*y+1=0) : ∃ f : K37 →+* ℝ, f r37 = y := by
  suffices h : ∀ (E : IntermediateField ℚ ℝ) (r : E), E = ℚ⟮2*high⟯ → (r:ℝ) = high →
      ∃ f : E →+* ℝ, f r = y from h K37 r37 fieldEq rfl
  intro E r he hr
  subst E
  let pb := IntermediateField.adjoin.powerBasis tInt
  have eq : pb.gen = 2*r := by
    apply Subtype.ext
    rw [IntermediateField.coe_mul,hr]
    have h2 : ((2 : ℚ⟮2*high⟯):ℝ) = 2 := map_ofNat (ℚ⟮2*high⟯).val 2
    rw [h2]
    rfl
  have rel : 4*r^3-4*r+1=0 := by
    apply Subtype.ext
    norm_num [hr]
    exact rootSpec.2.2.1
  have heval : aeval (2*y) (minpoly ℚ pb.gen) = 0 := by
    rw [eq,gMin r rel]
    exact gRoot y hy
  let f := pb.lift (2*y) heval
  refine ⟨f.toRingHom,?_⟩
  have e : f pb.gen = 2*y := pb.lift_gen _ _
  rw [eq,map_mul,map_ofNat] at e
  change f r = y
  linarith
end
end FVLT.Curve37.Two
