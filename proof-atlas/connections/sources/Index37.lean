import Smooth37
namespace FVLT.Curve37
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section
open scoped Classical
set_option maxHeartbeats 1100000
variable (q : Nat.Primes)
abbrev W := E.baseChange ℚ_[q]

theorem localMinimal : (W q).IsMinimal ℤ_[q] := by
  have eq : W q = (curve ℤ_[q]).map (algebraMap ℤ_[q] ℚ_[q]) := by
    rw [curveMap]; exact curveMap (algebraMap ℚ ℚ_[q])
  have hi : (W q).IsIntegral ℤ_[q] := ⟨curve ℤ_[q],eq⟩
  constructor
  unfold MaximalFor
  simp only [one_smul]
  refine ⟨hi,?_⟩
  intro v hv _
  obtain ⟨N,e⟩ := hv.integral
  obtain ⟨b,hb⟩ := (modelAt q).eco v N (by rw [← eq]; exact e)
  rw [← Subtype.coe_le_coe,valuation_Δ_aux_eq_of_isIntegral,
    valuation_Δ_aux_eq_of_isIntegral,variableChange_Δ,map_mul,map_pow,← hb]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le
    ((maximalIdeal ℤ_[q]).valuation_le_one (K:=ℚ_[q]) b))

instance localElliptic : (W q).IsElliptic := by
  change (E.map (algebraMap ℚ ℚ_[q])).IsElliptic
  infer_instance

abbrev G := (W q).toAffine.Point

/-- Smooth reduction in affine coordinates. Points without integral affine
coordinates reduce to infinity. Only integral points need the affine test. -/
def smoothReduction : G q → Prop
  | .zero => True
  | .some x y _ => ∀ a b : ℤ_[q], (a:ℚ_[q]) = x → (b:ℚ_[q]) = y →
      (curve (ZMod q.val)).toAffine.Nonsingular (PadicInt.toZMod a) (PadicInt.toZMod b)

theorem allSmooth (Q : G q) : smoothReduction q Q := by
  cases Q with
  | zero => trivial
  | some x y h =>
    intro a b ha hb
    apply smooth
    apply IsFractionRing.injective ℤ_[q] ℚ_[q]
    rw [map_add,map_pow,map_sub,map_pow]
    change (b:ℚ_[q])^2 + b = (a:ℚ_[q])^3-a
    rw [ha,hb]
    have e := h.1
    rw [Affine.equation_iff] at e
    have hw : W q = curve ℚ_[q] := curveMap (algebraMap ℚ ℚ_[q])
    rw [hw] at e
    simpa [curve,sub_eq_add_neg] using e

def E0 : AddSubgroup (G q) where
  carrier := {Q | smoothReduction q Q}
  zero_mem' := allSmooth q 0
  add_mem' := fun _ _ => allSmooth q _
  neg_mem' := fun _ => allSmooth q _

def tamagawa := (E0 q).index
theorem localOne : tamagawa q = 1 := by
  apply AddSubgroup.index_eq_one.mpr
  exact top_unique fun Q _ => allSmooth q Q

theorem productOne : (∏ᶠ p : Nat.Primes, tamagawa p) = 1 := by simp [localOne]

#print axioms localMinimal
#print axioms productOne
end
end FVLT.Curve37
