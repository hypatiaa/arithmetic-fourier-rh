import GlobalUnits37Apply
namespace FVLT.Curve37.Two
open NumberField UniqueFactorizationMonoid
noncomputable section

theorem evenMultiset37 {R : Type} [DecidableEq R] (s : Multiset R)
    (he : ∀ p, Even (s.count p)) : ∃ t : Multiset R, s = t+t := by
  choose m hm using he
  refine ⟨∑ p ∈ s.toFinset, m p • ({p} : Multiset R), ?_⟩
  rw [← Finset.sum_add_distrib]
  exact (Multiset.toFinset_sum_count_nsmul_eq s).symm.trans
    (Finset.sum_congr rfl (fun p _ => by rw [hm p,add_smul]))

theorem evenFactors37 {R : Type} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R] (x : R) (hx : x ≠ 0)
    (he : ∀ p, Even ((normalizedFactors x).count p)) :
    ∃ u : Rˣ, ∃ t : R, x = u.val * t^2 := by
  obtain ⟨t,ht⟩ := evenMultiset37 _ he
  obtain ⟨u,hu⟩ := prod_normalizedFactors hx
  refine ⟨u,t.prod,?_⟩
  rw [← hu,ht,Multiset.prod_add,pow_two,mul_comm]

theorem evenToUnit {K : Type} [Field K] [NumberField K]
    [UniqueFactorizationMonoid (𝓞 K)] [NormalizationMonoid (𝓞 K)] [DecidableEq (𝓞 K)]
    (A : K) (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0) (eq : A * (y : K)^2 = (x : K))
    (he : ∀ p, Even ((normalizedFactors x).count p)) :
    ∃ u : (𝓞 K)ˣ, ∃ z : K, z ≠ 0 ∧ A = (u.val : K) * z^2 := by
  obtain ⟨u,t,ht⟩ := evenFactors37 x hx he
  have ht0 : (t : K) ≠ 0 := by
    intro hz
    have e : t = 0 := Subtype.ext hz
    apply hx
    simp [ht,e]
  have hy0 : (y : K) ≠ 0 := fun h => hy (Subtype.ext h)
  refine ⟨u,(t:K)/(y:K), div_ne_zero ht0 hy0,?_⟩
  rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hy0),eq,ht]
  exact (map_mul (algebraMap (𝓞 K) K) u.val (t^2)).trans
    (congrArg ((u.val : K) * ·) (map_pow (algebraMap (𝓞 K) K) t 2))

#print axioms evenToUnit
#check evenToUnit
end
end FVLT.Curve37.Two
