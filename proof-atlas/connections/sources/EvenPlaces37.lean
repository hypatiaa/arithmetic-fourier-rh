import DiscField37
import GlobalUnits37Even
import GlobalUnits37Apply
import KummerLift37Data
open NumberField IsDedekindDomain UniqueFactorizationMonoid
namespace FVLT.Curve37.Two
noncomputable section
set_option maxHeartbeats 1600000
def EvenPlaces (A : K37) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K37), ∃ z, v.valuation K37 A = z^2

theorem evenUnit (A : K37) (ha : A ≠ 0) (he : EvenPlaces A) :
    ∃ u : (𝓞 K37)ˣ, ∃ z : K37, z ≠ 0 ∧ A = (u.val : K37)*z^2 := by
  classical
  let := cubicPID
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := 𝓞 K37)
  obtain ⟨b,y,hy,rfl⟩ := IsFractionRing.div_surjective (𝓞 K37) A
  have hy0 := nonZeroDivisors.ne_zero hy
  have hy1 : (y:K37) ≠ 0 := fun h => hy0 (Subtype.ext h)
  let x := b*y
  have hx : x ≠ 0 := mul_ne_zero (fun h => ha (by rw [h,map_zero,zero_div])) hy0
  have eq : (b:K37)/(y:K37)*(y:K37)^2 = (x:K37) := by
    change _ = algebraMap (𝓞 K37) K37 (b*y)
    rw [map_mul]
    change _ = (b:K37)*(y:K37)
    field_simp
  refine evenToUnit _ x y hx hy0 eq ?_
  intro p
  by_cases hp : p ∈ normalizedFactors x
  case neg => rw [Multiset.count_eq_zero_of_notMem hp]; exact Even.zero
  have prime := prime_of_normalized_factor p hp
  let v : HeightOneSpectrum (𝓞 K37) :=
    ⟨Ideal.span {p},(Ideal.span_singleton_prime prime.ne_zero).mpr prime,
      fun h => prime.ne_zero (Ideal.span_singleton_eq_bot.mp h)⟩
  have m : multiplicity p x = (normalizedFactors x).count p := by
    have fm := FiniteMultiplicity.of_prime_left prime hx
    rw [← ENat.natCast_inj,←fm.emultiplicity_eq_multiplicity,
      emultiplicity_eq_count_normalizedFactors prime.irreducible hx,normalize_normalized_factor p hp]
  obtain ⟨z,hz⟩ := he v
  have h : v.intValuation x = (z * v.valuation K37 (y:K37))^2 := by
    rw [← v.valuation_of_algebraMap (K:=K37)]
    change v.valuation K37 (x:K37) = _
    rw [← eq,map_mul,map_pow,mul_pow,←hz]
  rw [v.intValuation_eq_exp_neg_multiplicity hx] at h
  have e := congrArg WithZero.log h
  rw [WithZero.log_exp,WithZero.log_pow,two_nsmul] at e
  change -((multiplicity (Ideal.span {p}) (Ideal.span {x}) : ℕ) : ℤ) = _ at e
  rw [Ideal.multiplicity_span_eq_multiplicity,m] at e
  exact ⟨(-(z * v.valuation K37 (y:K37)).log).toNat,by omega⟩

def RealPoint (A : K37) : Prop :=
  ∃ x : ℝ, 0 < cubic x ∧ ∀ σ : K37 →+* ℝ, ∃ w : ℝ, x - σ r37 = σ A * w^2

theorem reduceEverywhere (A : K37) (ha : A ≠ 0) (he : EvenPlaces A) (hr : RealPoint A) :
    ∃ a b c : Bool, realAllowed a b c ∧ ∃ z : K37, z ≠ 0 ∧ A = unitRep a b c r37 * z^2 :=
  reduceUnitReal A (evenUnit A ha he) hr

theorem twoLabels (A : K37) (ha : A ≠ 0) (he : EvenPlaces A) (hr : RealPoint A) :
    ∃ c : Bool, ∃ z : K37, z ≠ 0 ∧ A = value (label c) * z^2 := by
  obtain ⟨a,b,c,h,t⟩ := reduceEverywhere A ha he hr
  obtain ⟨rfl,rfl⟩ := (filterUnits a b c).mp h
  exact ⟨c,t⟩

#print axioms twoLabels
end
end FVLT.Curve37.Two
