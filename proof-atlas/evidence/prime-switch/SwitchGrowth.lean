import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PrimeSwitch

namespace SwitchGrowth

/-- Uniform bounds on positive integer cutoffs. -/
def PowerBound (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |f n| ≤ C * (n : ℝ) ^ a

/-- A prime switch (indeed any integer scale at least two) preserves a positive
power bound in both directions, uniformly over the cutoffs. -/
theorem difference_iff (p : ℕ) (hp : 2 ≤ p) (a : ℝ) (ha : 0 < a)
    (f g : ℕ → ℝ) (hf : f 0 = 0) (hg : ∀ n, g n = f n - f (n / p)) :
    PowerBound g a ↔ PowerBound f a := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let b : ℝ := (p : ℝ) ^ a
  have hb : 1 < b := Real.one_lt_rpow hp' ha
  have hscale (n : ℕ) : ((n / p : ℕ) : ℝ) ^ a * b ≤ (n : ℝ) ^ a := by
    rw [← Real.mul_rpow (by positivity) (by positivity) ]
    apply Real.rpow_le_rpow (by positivity) _ ha.le
    exact_mod_cast Nat.div_mul_le_self n p
  constructor
  · rintro ⟨C,hC,h⟩
    let K := C / (b - 1)
    have hK : 0 ≤ K := div_nonneg hC (by linarith)
    have he : K * (b - 1) = C := div_mul_cancel₀ _ (by linarith)
    refine ⟨K*b, mul_nonneg hK (by linarith), ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hsmall : |f (n/p)| ≤ K * b * ((n/p : ℕ) : ℝ)^a := by
        by_cases hz : n/p = 0
        · rw [hz, hf, abs_zero]
          positivity
        · exact ih _ (Nat.div_lt_self hn (by omega)) (Nat.pos_of_ne_zero hz)
      have hmain := mul_le_mul_of_nonneg_left (hscale n) hK
      have hid : f n = g n + f (n/p) := by rw [hg]; ring
      calc
        |f n| = |g n + f (n/p)| := congrArg abs hid
        _ ≤ |g n| + |f (n/p)| := abs_add_le ..
        _ ≤ C * (n:ℝ)^a + (K*b) * ((n/p : ℕ):ℝ)^a := add_le_add (h n hn) hsmall
        _ ≤ (K*b) * (n:ℝ)^a := by rw [← he]; linarith only [hmain]
  · rintro ⟨C,hC,h⟩
    refine ⟨C+C, by positivity, ?_⟩
    intro n hn
    have hsmall : |f (n/p)| ≤ C*(n:ℝ)^a := by
      by_cases hz : n/p = 0
      · rw [hz,hf,abs_zero]; positivity
      · exact (h _ (Nat.pos_of_ne_zero hz)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self n p) ha.le) hC)
    rw [hg, add_mul]
    exact (abs_sub (f n) (f (n/p))).trans (add_le_add (h n hn) hsmall)

theorem band_power_iff {p q : ℕ} (hp : p.Prime) (hq : q.Coprime p)
    {a : ℝ} (ha : 0 < a) :
    PowerBound (fun n => (PrimeSwitch.band q n : ℝ)) a ↔
    PowerBound (fun n => (PrimeSwitch.band (q*p) n : ℝ)) a := by
  apply difference_iff p hp.two_le a ha
  · simp
  · intro n
    exact_mod_cast PrimeSwitch.band_switch hp hq n

#print axioms difference_iff
#print axioms band_power_iff
end SwitchGrowth
