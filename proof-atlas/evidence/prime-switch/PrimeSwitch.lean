import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel

open ArithmeticFunction Finset

namespace PrimeSwitch

/-- The signed Möbius sum on the integers in `(lo, hi]` coprime to `q`. -/
def interval (q lo hi : ℕ) : ℤ :=
  ∑ n ∈ (Ioc lo hi).filter (q.Coprime ·), moebius n

/-- The signed Möbius sum on the upper dyadic band `(X/2, X]` coprime to `q`. -/
def band (q X : ℕ) : ℤ := interval q (X / 2) X

private theorem moebius_prime_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    moebius (p * m) = if p ∣ m then 0 else -moebius m := by
  by_cases h : p ∣ m
  · rw [ite_eq_left h]
    obtain ⟨k, rfl⟩ := h
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) ⟨k, by rw [mul_assoc]⟩
  · rw [ite_eq_right h]
    have hm := isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr h)
    rwa [moebius_apply_prime hp, neg_one_mul] at hm

/-- A prime switch on arbitrary natural endpoints. The lower endpoint stays strict. -/
theorem interval_switch {p q : ℕ} (hp : p.Prime) (hq : q.Coprime p) (lo hi : ℕ) :
    interval q lo hi = interval (q * p) lo hi - interval (q * p) (lo / p) (hi / p) := by
  classical
  let s := (Ioc lo hi).filter (q.Coprime ·)
  have hcop (a b : ℕ) : ((Ioc a b).filter (q.Coprime ·)).filter (fun n => ¬ p ∣ n) =
      (Ioc a b).filter ((q * p).Coprime ·) := by
    ext n
    simp [and_assoc, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
  have hmul : s.filter (fun n => p ∣ n) =
      ((Ioc (lo / p) (hi / p)).filter (q.Coprime ·)).image (p * ·) := by
    ext n
    simp only [s, mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨⟨hl, hh⟩, hc⟩, ⟨m, rfl⟩⟩
      exact ⟨m, ⟨⟨(Nat.div_lt_iff_lt_mul hp.pos).2 (by rwa [Nat.mul_comm]),
        (Nat.le_div_iff_mul_le hp.pos).2 (by rwa [Nat.mul_comm])⟩,
        (Nat.coprime_mul_iff_right.mp hc).2⟩, rfl⟩
    · rintro ⟨m, ⟨⟨hl, hh⟩, hc⟩, rfl⟩
      exact ⟨⟨⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp.pos).1 hl,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).1 hh⟩,
        Nat.coprime_mul_iff_right.mpr ⟨hq, hc⟩⟩, ⟨m, rfl⟩⟩
  have hsplit := sum_filter_add_sum_filter_not s (fun n => p ∣ n) moebius
  have hnegative : (∑ n ∈ s.filter (fun n => p ∣ n), moebius n) =
      -interval (q * p) (lo / p) (hi / p) := by
    have hinj : Function.Injective (fun m : ℕ => p * m) :=
      fun _ _ h => Nat.mul_left_cancel hp.pos h
    have hweight (m : ℕ) : moebius (p * m) = if ¬ p ∣ m then -moebius m else 0 := by
      by_cases h : p ∣ m <;> simp [moebius_prime_mul hp, h]
    rw [hmul, sum_image hinj.injOn]
    simp_rw [hweight]
    rw [← sum_filter, hcop, sum_neg_distrib]
    rfl
  change (∑ n ∈ s, moebius n) = _
  rw [hnegative, hcop lo hi] at hsplit
  rw [← hsplit]
  unfold interval
  abel

/-- At dyadic endpoints, the same switch moves the prime component to `X/p`. -/
theorem band_switch {p q : ℕ} (hp : p.Prime) (hq : q.Coprime p) (X : ℕ) :
    band q X = band (q * p) X - band (q * p) (X / p) := by
  simpa only [band, Nat.div_div_eq_div_mul, Nat.mul_comm 2 p] using
    interval_switch hp hq (X / 2) X

theorem band_switch_five (X : ℕ) : band 6 X = band 30 X - band 30 (X / 5) :=
  band_switch (by decide : Nat.Prime 5) (by decide : Nat.Coprime 6 5) X

theorem band_switch_seven (X : ℕ) : band 30 X = band 210 X - band 210 (X / 7) :=
  band_switch (by decide : Nat.Prime 7) (by decide : Nat.Coprime 30 7) X

theorem band_switch_five_seven (X : ℕ) :
    band 6 X = band 210 X - band 210 (X / 5) - band 210 (X / 7) + band 210 (X / 35) := by
  rw [band_switch_five, band_switch_seven X, band_switch_seven (X / 5),
    Nat.div_div_eq_div_mul]
  change band 210 X - band 210 (X / 7) - (band 210 (X / 5) - band 210 (X / 35)) = _
  abel

/-- Telescoping with the exact remainder at the last cutoff. -/
theorem band_switch_telescope {p q : ℕ} (hp : p.Prime) (hq : q.Coprime p) (X k : ℕ) :
    band (q * p) X = (∑ j ∈ range k, band q (X / p ^ j)) + band (q * p) (X / p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ, band_switch hp hq (X / p ^ k)]
      simp only [pow_succ, Nat.div_div_eq_div_mul]
      rw [ih]
      abel

@[simp] theorem band_zero (q : ℕ) : band q 0 = 0 := by
  unfold band interval
  simp

/-- When the last cutoff is below `1`, the inverse has no remainder. -/
theorem band_switch_inverse {p q X k : ℕ} (hp : p.Prime) (hq : q.Coprime p)
    (hk : X < p ^ k) : band (q * p) X = ∑ j ∈ range k, band q (X / p ^ j) := by
  rw [band_switch_telescope hp hq X k, Nat.div_eq_of_lt hk, band_zero, add_zero]

end PrimeSwitch
