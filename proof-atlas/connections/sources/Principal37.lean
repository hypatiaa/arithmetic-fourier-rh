import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic
namespace FVLT.Curve37
open NumberField NumberField.InfinitePlace Ideal
theorem principal37 {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) (hc : nrComplexPlaces K = 0)
    (hb : |discr K| ≤ 148) (t : 𝓞 K) (hn : Algebra.norm ℤ t = -2)
    (he : (t:K)^3 - 4*(t:K)+2=0) : IsPrincipalIdealRing (𝓞 K) := by
  apply _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp h
  rw [hd,hc] at h
  have hroot : Real.sqrt |(discr K : ℝ)| ≤ 13 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    have t0 : |(discr K : ℝ)| ≤ 148 := by exact_mod_cast hb
    linarith
  norm_num [Nat.factorial] at h
  have h3 : ((absNorm (I : Ideal (𝓞 K))):ℝ) < 3 := by linarith
  have hp0 := absNorm_pos_of_nonZeroDivisors I
  have hp1 : absNorm (I : Ideal (𝓞 K)) ≠ 1 := fun w => hp.ne_top (absNorm_eq_one_iff.mp w)
  have h3' : absNorm (I : Ideal (𝓞 K)) < 3 := by exact_mod_cast h3
  have heq : absNorm (I : Ideal (𝓞 K)) = 2 := by omega
  have h2 := absNorm_mem (I : Ideal (𝓞 K))
  rw [heq] at h2
  norm_num at h2
  have hcube : t^3 = (2*t-1)*2 := by
    apply (IsFractionRing.injective (𝓞 K) K)
    rw [map_pow,map_mul,map_sub,map_mul,map_one,map_ofNat]
    change (t:K)^3 = (2*(t:K)-1)*2
    linear_combination he
  have ht := hp.mem_of_pow_mem 3 (hcube.symm ▸ (I : Ideal (𝓞 K)).mul_mem_left (2*t-1) h2 : t^3 ∈ (I : Ideal (𝓞 K)))
  have sp : absNorm (Ideal.span {t}) = 2 := by rw [absNorm_span_singleton, hn]; rfl
  have p0 : Ideal.span {t} ≠ ⊥ := by intro hz; simp [hz] at sp
  have p1 : (Ideal.span {t}).IsMaximal :=
    (isPrime_of_irreducible_absNorm (sp.symm ▸ Nat.prime_two.prime.irreducible : Irreducible (absNorm (Ideal.span {t})))).isMaximal p0
  rw [← p1.eq_of_le hp.ne_top ((span_singleton_le_iff_mem _).mpr ht)]
  exact ⟨t, by rw [submodule_span_eq]⟩

#print axioms principal37
end FVLT.Curve37

