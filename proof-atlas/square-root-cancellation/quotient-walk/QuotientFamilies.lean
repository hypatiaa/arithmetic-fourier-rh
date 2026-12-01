import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open ArithmeticFunction Finset

namespace PrimeSwitch.QuotientFamilies

/-- Ordered divisor pairs in the moving part of the walk. The two nonzero
Möbius tests are equivalent to squarefreeness. -/
noncomputable def orderedPairs (B t : ℕ) : Finset (ℕ × ℕ) :=
  t.divisorsAntidiagonal.filter fun ab =>
    B < t ∧ ab.1 ≤ B ∧ ab.2 ≤ B ∧ ab.1 ≠ ab.2 ∧
    ab.1.Coprime 6 ∧ ab.2.Coprime 6 ∧ moebius ab.1 ≠ 0 ∧ moebius ab.2 ≠ 0

noncomputable def signedMultiplicity (B t : ℕ) : ℤ :=
  ∑ ab ∈ orderedPairs B t, moebius ab.1 * moebius ab.2

/-- Every ordered factorization of `d*p` comes by allocating the prime to
one of the two factors of an ordered factorization of `d`. -/
theorem antidiagonal_mul_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    (d * p).divisorsAntidiagonal =
      (d.divisorsAntidiagonal.image fun ab => (ab.1 * p, ab.2)) ∪
      (d.divisorsAntidiagonal.image fun ab => (ab.1, ab.2 * p)) := by
  ext ⟨a, b⟩
  simp only [mem_union, mem_image, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨he, hne⟩
    have hd : d ≠ 0 := left_ne_zero_of_mul hne
    have hdiv : p ∣ a * b := he ▸ dvd_mul_left p d
    rcases hp.dvd_mul.mp hdiv with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · left
      refine ⟨(c,b), ⟨?_, hd⟩, ?_⟩
      · change c * b = d
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he
      · simp [Nat.mul_comm]
    · right
      refine ⟨(a,c), ⟨?_, hd⟩, ?_⟩
      · change a * c = d
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he
      · simp [Nat.mul_comm]
  · rintro (⟨⟨c,e⟩, ⟨h, hn⟩, he⟩ | ⟨⟨c,e⟩, ⟨h, hn⟩, he⟩)
    all_goals
      cases he
      change c * e = d at h
      subst d
      exact ⟨by dsimp; ac_rfl, mul_ne_zero hn hp.ne_zero⟩

private theorem primeData {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    p.Coprime 6 ∧ moebius (5*p) = 1 ∧ moebius (7*p) = 1 ∧ p ≠ 35 := by
  have cop (k : ℕ) (hk : 0 < k) (hlt : k < p) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt)
  refine ⟨cop 6 (by decide) (by omega), ?_, ?_, ?_⟩
  · rw [isMultiplicative_moebius.map_mul_of_coprime (cop 5 (by decide) (by omega)).symm,
      moebius_apply_prime hp, moebius_apply_prime (by decide : Nat.Prime 5)]
    decide
  · rw [isMultiplicative_moebius.map_mul_of_coprime (cop 7 (by decide) h7).symm,
      moebius_apply_prime hp, moebius_apply_prime (by decide : Nat.Prime 7)]
    decide
  · rintro rfl
    exact (by decide : ¬ Nat.Prime 35) hp

private theorem mu35 : moebius 35 = 1 := by
  change moebius (5 * 7) = 1
  rw [isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 5 7),
    moebius_apply_prime (by decide : Nat.Prime 5), moebius_apply_prime (by decide : Nat.Prime 7)]
  decide

theorem orderedPairs_five_mul {B p : ℕ} (hp : p.Prime) (h7 : 7 < p)
    (hlo : B < 5*p) (hhi : 5*(5*p) ≤ 6*B) :
    orderedPairs B (5*p) = {(5,p), (p,5)} := by
  have hd : (5 : ℕ).divisorsAntidiagonal = {(1,5), (5,1)} := by decide
  have hc := (primeData hp h7).1
  have c5 : Nat.Coprime 5 6 := by decide
  have m5 := moebius_apply_prime (by decide : Nat.Prime 5)
  have mp := moebius_apply_prime hp
  have hf : (5*p).divisorsAntidiagonal = {(p,5), (5*p,1), (1,5*p), (5,p)} := by
    rw [antidiagonal_mul_prime 5 hp, hd]
    simp only [image_insert, image_singleton, one_mul, insert_union, singleton_union]
  ext z
  simp only [orderedPairs, hf, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz, hb⟩
    rcases hz with rfl | rfl | rfl | rfl <;> simp <;> (dsimp only at hb; omega)
  · rintro (rfl | rfl)
    all_goals exact ⟨by simp, hlo, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by assumption, by assumption, by dsimp only; omega, by dsimp only; omega⟩

theorem orderedPairs_thirtyfive_mul {B p : ℕ} (hp : p.Prime) (h7 : 7 < p)
    (hlo : B < 35*p) (hhi : 5*(35*p) ≤ 6*B) :
    orderedPairs B (35*p) =
      {(35,p), (p,35), (5,7*p), (7*p,5), (7,5*p), (5*p,7)} := by
  have hd : (35 : ℕ).divisorsAntidiagonal = {(1,35), (5,7), (7,5), (35,1)} := by decide
  obtain ⟨hc, m5, m7, h35⟩ := primeData hp h7
  have c5 : Nat.Coprime 5 6 := by decide
  have c7 : Nat.Coprime 7 6 := by decide
  have c35 : Nat.Coprime 35 6 := by decide
  have c5p : (5 * p).Coprime 6 := Nat.coprime_mul_iff_left.mpr ⟨c5, hc⟩
  have c7p : (7 * p).Coprime 6 := Nat.coprime_mul_iff_left.mpr ⟨c7, hc⟩
  have mu5 := moebius_apply_prime (by decide : Nat.Prime 5)
  have mu7 := moebius_apply_prime (by decide : Nat.Prime 7)
  have mp := moebius_apply_prime hp
  have mt := mu35
  have hf : (35*p).divisorsAntidiagonal =
      {(p,35), (5*p,7), (7*p,5), (35*p,1), (1,35*p), (5,7*p), (7,5*p), (35,p)} := by
    rw [antidiagonal_mul_prime 35 hp, hd]
    simp only [image_insert, image_singleton, one_mul, insert_union, singleton_union]
  ext z
  simp only [orderedPairs, hf, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz, hb⟩
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> (dsimp only at hb; omega)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals exact ⟨by simp, hlo, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by assumption, by assumption, by dsimp only; omega, by dsimp only; omega⟩

theorem signedMultiplicity_five_mul {B p : ℕ} (hp : p.Prime) (h7 : 7 < p)
    (hlo : B < 5*p) (hhi : 5*(5*p) ≤ 6*B) :
    signedMultiplicity B (5*p) = 2 := by
  simp [signedMultiplicity, orderedPairs_five_mul hp h7 hlo hhi,
    show 5 ≠ p by omega, moebius_apply_prime hp, moebius_apply_prime (by decide : Nat.Prime 5)]

theorem signedMultiplicity_thirtyfive_mul {B p : ℕ} (hp : p.Prime) (h7 : 7 < p)
    (hlo : B < 35*p) (hhi : 5*(35*p) ≤ 6*B) :
    signedMultiplicity B (35*p) = -6 := by
  obtain ⟨_, m5, m7, h35⟩ := primeData hp h7
  rw [signedMultiplicity, orderedPairs_thirtyfive_mul hp h7 hlo hhi]
  simp (disch := (simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega))
    [Finset.sum_insert, m5, m7, mu35, moebius_apply_prime hp,
    moebius_apply_prime (by decide : Nat.Prime 5), moebius_apply_prime (by decide : Nat.Prime 7)]

end PrimeSwitch.QuotientFamilies
