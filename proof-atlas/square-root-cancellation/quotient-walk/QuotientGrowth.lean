import QuotientVariation
import QuotientPrimeSupply

open Filter QuotientPrimeSupply QuotientVariation

namespace QuotientGrowth

/-- Enough primes in the two windows force large movement of each sign on the
actual quotient classes. Inputs are the same counts proved in QuotientPNT. -/
theorem of_prime_supply
    (supply : ∀ᶠ B : ℕ in atTop,
      (B : ℝ) / (200 * Real.log B) ≤ (familyPrimes B 5).card ∧
      (B : ℝ) / (1400 * Real.log B) ≤ (familyPrimes B 35).card) :
    ∀ᶠ B : ℕ in atTop,
      (B : ℝ)^2/(1000 * Real.log B) ≤ downward B ∧
      (B : ℝ)^2/(3000 * Real.log B) ≤ upward B := by
  filter_upwards [supply, eventually_ge_atTop (100 : ℕ)] with B h hb
  have hl : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hd := downward_bound hb (familyPrimes B 5) (fun _ hp => (mem_familyPrimes (by decide)).1 hp)
  have hu := upward_bound hb (familyPrimes B 35) (fun _ hp => (mem_familyPrimes (by decide)).1 hp)
  have hd' : 2*((familyPrimes B 5).card : ℝ)*B ≤ 10 * (downward B : ℝ) := by exact_mod_cast hd
  have hu' : 6*((familyPrimes B 35).card : ℝ)*B ≤ 10 * (upward B : ℝ) := by exact_mod_cast hu
  have hb0 : (0:ℝ) ≤ B := Nat.cast_nonneg _
  constructor
  · calc
      _ = ((B : ℝ)/(200 * Real.log B))*B/5 := by field_simp; ring
      _ ≤ ((familyPrimes B 5).card : ℝ)*B/5 := by gcongr; exact h.1
      _ ≤ _ := by linarith
  · calc
      _ = ((B : ℝ)/(1400 * Real.log B))*B*(7/15) := by field_simp; ring
      _ ≤ ((familyPrimes B 35).card : ℝ)*B*(7/15) := by gcongr; exact h.2
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (familyPrimes B 35).card) hb0]

end QuotientGrowth
