import DivisorPower

open Finset

namespace QuotientStrip

/-- Positive integers coprime to six through the quotient endpoint. -/
def unitsThrough (j : ℕ) := (Icc 1 j).filter fun k => k.Coprime 6

def C (j : ℕ) : ℤ := (unitsThrough j).card

/-- The signed coefficient of one factor in the walk. -/
def coefficient (a : ℕ) : ℤ := if a.Coprime 6 then ArithmeticFunction.moebius a else 0

/-- Difference of lower-endpoint contributions for a selected set of ordered pairs. -/
def shift (P : Finset (ℕ × ℕ)) (lo hi : ℕ) : ℤ :=
  ∑ p ∈ P, coefficient p.1 * coefficient p.2 *
    (C (hi / (p.1*p.2)) - C (lo / (p.1*p.2)))

private theorem unit_mono {lo hi : ℕ} (h : lo ≤ hi) : unitsThrough lo ⊆ unitsThrough hi := by
  intro k hk
  simp only [unitsThrough, mem_filter, mem_Icc] at hk ⊢
  exact ⟨⟨hk.1.1, hk.1.2.trans h⟩, hk.2⟩

/-- Multiplying each newly counted unit by the pair product embeds it in the strip. -/
private theorem endpoint_le {lo hi t : ℕ} (h : lo ≤ hi) (ht : 0 < t) :
    |C (hi/t) - C (lo/t)| ≤ (((Ioc lo hi).filter (t ∣ ·)).card : ℤ) := by
  let s := unitsThrough (hi/t) \ unitsThrough (lo/t)
  have hsub := unit_mono (Nat.div_le_div_right h (c := t))
  have hc : (s.card : ℤ) = C (hi/t) - C (lo/t) := by
    unfold C
    rw [show s.card = _ from Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]
  rw [← hc, abs_of_nonneg (by positivity)]
  exact_mod_cast (show s.card ≤ _ from Finset.card_le_card_of_injOn (· * t) (by
    intro k hk
    obtain ⟨hk, hnot⟩ := mem_sdiff.mp hk
    simp only [unitsThrough, mem_filter, mem_Icc] at hk hnot
    have hlow : lo/t < k := by by_contra! hh; exact hnot ⟨⟨hk.1.1, hh⟩, hk.2⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ht).mp hlow,
      (Nat.le_div_iff_mul_le ht).mp hk.1.2⟩, dvd_mul_left _ _⟩)
    (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_right ht heq))

/-- An arbitrary subset of ordered pairs costs at most the sum of squared divisor counts
on the strip, independently of the order used to select it. -/
theorem shift_le_strip (P : Finset (ℕ × ℕ)) {lo hi : ℕ} (h : lo ≤ hi)
    (hP : ∀ p ∈ P, 0 < p.1*p.2) :
    |shift P lo hi| ≤ ∑ n ∈ Ioc lo hi, (n.divisors.card : ℤ)^2 := by
  classical
  have hcoeff (a : ℕ) : |coefficient a| ≤ 1 := by
    unfold coefficient
    split
    · exact ArithmeticFunction.abs_moebius_le_one
    · simp
  calc
    _ ≤ ∑ p ∈ P, |coefficient p.1 * coefficient p.2 *
        (C (hi/(p.1*p.2)) - C (lo/(p.1*p.2)))| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ p ∈ P, (((Ioc lo hi).filter (p.1*p.2 ∣ ·)).card : ℤ) := by
      apply sum_le_sum
      intro p hp
      rw [abs_mul, abs_mul]
      have hw : |coefficient p.1| * |coefficient p.2| ≤ 1 := by
        simpa using mul_le_mul (hcoeff p.1) (hcoeff p.2) (abs_nonneg _) zero_le_one
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (endpoint_le h (hP p hp))
    _ = ∑ n ∈ Ioc lo hi, ((P.filter (fun p => p.1*p.2 ∣ n)).card : ℤ) := by
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      have hn0 : n ≠ 0 := by have := (mem_Ioc.mp hn).1; omega
      have hs : P.filter (fun p => p.1*p.2 ∣ n) ⊆ n.divisors ×ˢ n.divisors := by
        intro p hp
        have hd := (mem_filter.mp hp).2
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd, hn0⟩,
          Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd, hn0⟩⟩
      exact_mod_cast (show _ ≤ n.divisors.card^2 by simpa [sq] using card_le_card hs)

def lower (B : ℕ) := ((B+1)^2-1)/2

/-- The shifted lower endpoint lies exactly B integers above the integral half endpoint. -/
theorem lower_eq (B : ℕ) : lower B = B^2/2 + B := by
  unfold lower
  rw [show (B+1)^2-1 = B^2+B*2 by rw [show (B+1)^2 = (B^2+B*2)+1 by ring]; omega]
  omega

/-- Successive quotient floors agree with the single quotient used in the half walk. -/
theorem half_quotient (H t : ℕ) : H/2/t = H/t/2 := by
  simp only [Nat.div_div_eq_div_mul, Nat.mul_comm 2 t]

/-- Uniform all-epsilon replacement for every set of positive ordered pairs, hence for
every product prefix of the off-diagonal walk. The constant depends only on epsilon. -/
theorem uniform_shift {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : ℕ), 1 ≤ B → ∀ P : Finset (ℕ × ℕ),
      (∀ p ∈ P, 0 < p.1*p.2) →
      (|shift P (B^2/2) (lower B)| : ℝ) ≤ K*(B:ℝ)^(1+2*e) := by
  obtain ⟨D,hD,hdiv⟩ := FourthMoment.divisorPower (show 0 < e/2 by linarith)
  refine ⟨D^2, sq_nonneg _, ?_⟩
  intro B hB P hP
  have hpos : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hlow : B^2/2 ≤ lower B := by rw [lower_eq]; omega
  have htop : lower B ≤ B^2 := by
    by_cases h1 : B = 1
    · subst B; decide
    have h2 : 2 ≤ B := by omega
    have : 2*B ≤ B^2 := by nlinarith [Nat.mul_le_mul_right B h2]
    rw [lower_eq]; omega
  calc
    _ ≤ ∑ n ∈ Ioc (B^2/2) (lower B), (n.divisors.card : ℝ)^2 := by
      exact_mod_cast shift_le_strip P hlow hP
    _ ≤ ∑ _n ∈ Ioc (B^2/2) (lower B), D^2*(B:ℝ)^(2*e) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
      have hn0 : 0 < n := by omega
      have hu' : (n:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast hu.trans htop
      have hp := Real.rpow_le_rpow (Nat.cast_nonneg n) hu' (show 0 ≤ e/2 by linarith)
      have hpow : ((B:ℝ)^2)^(e/2) = (B:ℝ)^e := by
        rw [← Real.rpow_natCast_mul hpos.le]
        congr 1
        push_cast
        ring
      have hd := (hdiv n hn0).trans (mul_le_mul_of_nonneg_left (hp.trans_eq hpow) hD)
      calc
        _ ≤ (D*(B:ℝ)^e)^2 := pow_le_pow_left₀ (by positivity) hd 2
        _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hpos.le]; congr 2; push_cast; ring
    _ = _ := by
      rw [sum_const, Nat.card_Ioc, lower_eq, Nat.add_sub_cancel_left, nsmul_eq_mul,
        Real.rpow_add hpos, Real.rpow_one]
      ring

end QuotientStrip
