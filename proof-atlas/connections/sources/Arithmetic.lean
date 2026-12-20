import Mathlib

/- The final arithmetic comparison. No claim here of producing the local inputs. -/
namespace FVLT.BSD
/-- For a normalized quotient a/b and group order h, this is X_p.
    Positivity of a,b,h is required at reconstruction. -/
def discrepancy (a b h p : ℕ) : ℤ :=
  (padicValNat p a : ℤ) - padicValNat p b - padicValNat p h

/-- The non-CM argument needs both one-sided estimates. -/
theorem paired {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by omega

/-- For CM rank one, the partner of rank zero supplies a known zero. -/
theorem knownPartner {x y : ℤ} (hy : y = 0) (h : x + y = 0) : x = 0 := by omega

theorem pairAloneInsufficient : ∃ x y : ℤ, x + y = 0 ∧ x ≠ 0 :=
  ⟨1,-1,by decide⟩

theorem reconstruct {a b h : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0)
    (allPrimes : ∀ p : ℕ, p.Prime → discrepancy a b h p = 0) :
    a = b * h := by
  have he : a.factorization = (b*h).factorization := by
    ext p
    by_cases hp : p.Prime
    · let _ : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, padicValNat.mul hb hh]
      have hv := allPrimes p hp
      unfold discrepancy at hv
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
          Nat.factorization_eq_zero_of_not_prime _ hp]
  have hprod := Nat.prod_factorization_pow_eq_self ha
  rw [he, Nat.prod_factorization_pow_eq_self (mul_ne_zero hb hh)] at hprod
  exact hprod.symm

/-- The arithmetic end of the low-corank proof. The equation norm is the
    rationality input in cleared form. The partner may depend on the odd prime.
    None of these numbers is identified here with a curve invariant. -/
theorem leadingFromComparisons
    (C Ω R : ℂ) (t T a b h : ℕ) (ht : t ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0)
    (norm : C * (t : ℂ)^2 * b = Ω * R * T * a)
    (atTwo : discrepancy a b h 2 = 0)
    (odd : ∀ p : ℕ, p.Prime → p ≠ 2 →
       ∃ y : ℤ, discrepancy a b h p + y = 0 ∧
         ((0 ≤ discrepancy a b h p ∧ 0 ≤ y) ∨ y = 0)) :
    C = Ω * R * h * T / (t : ℂ)^2 := by
  have he : a = b*h := by
    apply reconstruct ha hb hh
    intro p hp
    by_cases h2 : p = 2
    · exact h2 ▸ atTwo
    obtain ⟨y,hpair,hy⟩ := odd p hp h2
    rcases hy with ⟨hx,hy⟩ | hy
    · exact (paired hx hy hpair).1
    · exact knownPartner hy hpair
  rw [he, Nat.cast_mul] at norm
  apply (eq_div_iff (pow_ne_zero 2 (by exact_mod_cast ht : (t : ℂ) ≠ 0))).2
  apply mul_right_cancel₀ (by exact_mod_cast hb : (b : ℂ) ≠ 0)
  rw [norm]
  ring

#print axioms paired
#print axioms knownPartner
#print axioms pairAloneInsufficient
#print axioms reconstruct
#print axioms leadingFromComparisons
end FVLT.BSD
