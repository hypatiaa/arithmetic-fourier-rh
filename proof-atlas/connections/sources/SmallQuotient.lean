import Arithmetic

/- A benchmark-specific reduction. Neither analytic bounds nor the global arithmetic
   interpretation of the inputs are assumed to follow from a finite computation. -/
namespace FVLT.BSD

theorem smallQuotient {a b h : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (small : a < 2*b)
    (lower : ∀ p : ℕ, p.Prime → 0 ≤ discrepancy a b h p) :
    h = 1 ∧ a = b := by
  have dvd : b*h ∣ a := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.mul_pos hb hh).ne' ha.ne').mp
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, padicValNat.mul hb.ne' hh.ne']
    have he := lower p hp
    unfold discrepancy at he
    omega
  have bh := Nat.le_of_dvd ha dvd
  have h1 : h = 1 := by
    by_contra hn
    have := Nat.mul_le_mul_left b (show 2 ≤ h by omega)
    omega
  rw [h1,mul_one] at dvd
  obtain ⟨k,hk⟩ := dvd
  have hk1 : k = 1 := by
    have hk0 : k ≠ 0 := by intro e; simp [e] at hk; omega
    by_contra hn
    have := Nat.mul_le_mul_left b (show 2 ≤ k by omega)
    omega
  exact ⟨h1,by simpa [hk1] using hk⟩

/-- For the normalization of 37a1 the only analytic bounds used are
    0 < L'(1) < 31/100, period > 4, and generator height > 1/20.
    The derivative, period, basis, rationality, Sha interpretation, and prime
    inequalities are inputs, not results about 37a1 established by this lemma. -/
theorem benchmark37 {D Ω H : ℝ} {a b h : ℕ}
    (hD : 0 < D) (hD' : D < 31/100) (hΩ : 4 < Ω) (hH : 1/20 < H)
    (hb : 0 < b) (hh : 0 < h)
    (rational : D * b = Ω * H * a)
    (two : 0 ≤ discrepancy a b h 2)
    (odd : ∀ p : ℕ, p.Prime → p ≠ 2 → 0 ≤ discrepancy a b h p) :
    h = 1 ∧ D = Ω * H := by
  have bpos : (0:ℝ) < b := by exact_mod_cast hb
  have ha : 0 < a := by
    by_contra hn
    have : a = 0 := by omega
    rw [this,Nat.cast_zero,mul_zero] at rational
    exact (mul_pos hD bpos).ne rational.symm
  have hp : (1:ℝ)/5 < Ω*H := by nlinarith
  have hs : a < 2*b := by
    have hc : (a:ℝ) < 2*b := by
      have h1 := mul_lt_mul_of_pos_right hD' bpos
      have h2 := mul_lt_mul_of_pos_right hp (by exact_mod_cast ha : (0:ℝ) < a)
      linarith
    exact_mod_cast hc
  have hl : ∀ p : ℕ, p.Prime → 0 ≤ discrepancy a b h p := by
    intro p pp
    by_cases e : p = 2
    · simpa [e] using two
    exact odd p pp e
  obtain ⟨h1,hab⟩ := smallQuotient ha hb hh hs hl
  rw [hab] at rational
  exact ⟨h1,mul_right_cancel₀ bpos.ne' rational⟩

/-- A bound alone is insufficient. A positive integer Sha order of one
    and candidate quotient 3/2 pass the bound, but fail at two. -/
theorem missingTwo :
    (3:ℚ)/2 < 31/20 ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → 0 ≤ discrepancy 3 2 1 p)
      ∧ ¬(2*1 ∣ (3:ℕ)) := by
  refine ⟨by norm_num, ?_, by decide⟩
  intro p hp hp2
  have hnd : ¬ p ∣ 2 := fun d => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
  have h1 : ¬ p ∣ 1 := hp.not_dvd_one
  simp [discrepancy,padicValNat.eq_zero_of_not_dvd hnd,padicValNat.eq_zero_of_not_dvd h1]

#print axioms smallQuotient
#print axioms benchmark37
#print axioms missingTwo
end FVLT.BSD
