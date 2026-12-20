import Sha37
import Descent37
namespace FVLT.Curve37
noncomputable section
attribute [local instance] shaFinite

theorem shaPrimeDivisor {p : ℕ} (hp : p.Prime) :
    p ∣ shaOrder ↔ ∃ x : Sha, x ≠ 0 ∧ p • x = 0 := by
  constructor
  · intro d
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,h⟩ := exists_prime_addOrderOf_dvd_card' (G := Sha) p d
    refine ⟨x,?_,by rw [← h]; exact addOrderOf_nsmul_eq_zero x⟩
    intro e
    rw [e,addOrderOf_zero] at h
    exact hp.ne_one h.symm
  · rintro ⟨x,ne,h⟩
    have d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    rcases (Nat.dvd_prime hp).mp d with a|a
    · exact (ne (by simpa using a)).elim
    · rw [← a]
      exact addOrderOf_dvd_natCard x

/-- A sufficient descent certificate. No Selmer group construction is assumed globally. -/
structure SmallDescent (p : ℕ) where
  S : Type
  [groupS : AddCommGroup S]
  [finiteS : Finite S]
  δ : E.Point →+ S
  π : S →+ Sha
  kernel : ∀ Q, δ Q = 0 ↔ ∃ R, Q = p • R
  exactAtS : π.ker = δ.range
  lifts : ∀ x, p • x = 0 → x ∈ π.range
  bound : Nat.card S < p^2

theorem excludePrime {p : ℕ} (hp : p.Prime) (c : SmallDescent p) : ¬ p ∣ shaOrder := by
  intro d
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,h⟩ := exists_prime_addOrderOf_dvd_card' (G := Sha) p d
  let := c.groupS
  let := c.finiteS
  exact noSmallDescent hp.pos c.δ c.π c.kernel c.exactAtS c.lifts c.bound x h

theorem finiteDescentTest {B : ℕ} (hb : shaOrder ≤ B)
    (cert : ∀ p : ℕ, p.Prime → p ≤ B → Nonempty (SmallDescent p)) : shaOrder = 1 := by
  by_contra h
  obtain ⟨p,hp,d,_⟩ := primeWitness h
  obtain ⟨c⟩ := cert p hp ((Nat.le_of_dvd shaPos d).trans hb)
  exact excludePrime hp c d

theorem allDescentTest (cert : ∀ p : ℕ, p.Prime → Nonempty (SmallDescent p)) :
    shaOrder = 1 := finiteDescentTest le_rfl fun p hp _ => cert p hp

#print axioms shaPrimeDivisor
#print axioms excludePrime
#print axioms finiteDescentTest
#print axioms allDescentTest
#check allDescentTest
end
end FVLT.Curve37
