import ArithmeticFactors37
import Mathlib.GroupTheory.Perm.Cycle.Type
import OAI.NumberTheory.ShaFiniteness.Comparator
namespace FVLT.Curve37
open WeierstrassCurve FVLT.BSD
noncomputable section

abbrev Sha : Type _ := ↥(E.tateShafarevich)
theorem shaFinite : Finite Sha := Affine.Rat.finite_tateShafarevich E
attribute [local instance] shaFinite

def shaOrder := Nat.card Sha
theorem shaPos : 0 < shaOrder := Nat.card_pos

theorem shaOneIff : shaOrder = 1 ↔ Subsingleton Sha := by
  exact Nat.card_eq_one_iff_unique.trans ⟨fun h => h.1,fun h => ⟨h,inferInstance⟩⟩

theorem shaLocalGlobal : shaOrder = 1 ↔ E.tateShafarevich = ⊥ := by
  rw [shaOneIff]
  constructor
  · intro h
    apply bot_unique
    intro x hx
    exact congrArg (fun z : Sha => z.val) (h.elim ⟨x,hx⟩ 0)
  · intro h
    change Subsingleton ↥(E.tateShafarevich)
    rw [h]
    infer_instance

theorem primeWitness (h : shaOrder ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ shaOrder ∧ ∃ x : Sha, addOrderOf x = p := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd h
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,d,exists_prime_addOrderOf_dvd_card' (G := Sha) p d⟩

theorem shaPrimeTest : shaOrder = 1 ↔
    ∀ p : ℕ, p.Prime → ∀ x : Sha, p • x = 0 → x = 0 := by
  constructor
  · exact fun h _ _ x _ => (shaOneIff.mp h).elim x 0
  · intro test
    by_contra h
    obtain ⟨p,hp,_,x,e⟩ := primeWitness h
    have z := test p hp x (e ▸ addOrderOf_nsmul_eq_zero x)
    rw [z,addOrderOf_zero] at e
    exact hp.ne_one e.symm

theorem oneFromUpper {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L)
    (bound : (shaOrder : ℝ) ≤ normalized L) : shaOrder = 1 := by
  have h : shaOrder < 2 := by exact_mod_cast lt_of_le_of_lt bound (normalizedInterval hc hd).2
  have := shaPos
  omega

theorem shaLeading {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L)
    (hdiv : ∃ k : ℕ, normalized L = (↑(shaOrder*k : ℕ):ℝ)) :
    shaOrder = 1 ∧ lead L =
      ((neronPeriod * regulator * shaOrder * T / (torsionOrder:ℝ)^2 : ℝ):ℂ) :=
  finishIfMultiple hc hd shaOrder shaPos hdiv

#print axioms Affine.Rat.finite_tateShafarevich
#print axioms shaFinite
#print axioms shaPos
#print axioms shaPrimeTest
#print axioms shaLeading
#check shaLeading
end
end FVLT.Curve37
