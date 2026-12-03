import PrimeSwitch
import QuotientInterior
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ArithmeticFunction Finset PrimeSwitch QuotientInterior

namespace FiniteHurstTransfer

/-- The usual Mertens sum on positive integers through the natural cutoff. -/
def mertens (X : ℕ) : ℤ := ∑ n ∈ Ioc 0 X, moebius n

/-- External finite input from Hurst's computation, §6.1 of arXiv:1610.08551.
The transfer uses this as a hypothesis. -/
def HurstFiniteMertens : Prop :=
  ∀ X : ℕ, 33 ≤ X → X ≤ 10^16 →
    |(mertens X : ℝ)| ≤ (571 / 1000 : ℝ) * Real.sqrt X

/-- The two-prime restoration, using the same integer endpoints and signed band as
the prime-switch package. -/
theorem mertens_eq_band_sub (X : ℕ) :
    mertens X = band 6 X - band 6 (X / 3) := by
  have hsplit := interval_switch (p := 2) (q := 1) (by decide) (by decide) 0 X
  have hamb : mertens X = interval 2 0 X - interval 2 0 (X / 2) := by
    simpa [mertens, interval] using hsplit
  have hband : interval 2 0 (X / 2) + band 2 X = interval 2 0 X := by
    have h := sum_Ioc_consecutive (fun n : ℕ => if (2 : ℕ).Coprime n then moebius n else 0)
      (Nat.zero_le (X / 2)) (Nat.div_le_self X 2)
    simpa only [interval, band, sum_filter] using h
  have hswitch : band 2 X = band 6 X - band 6 (X / 3) :=
    band_switch (p := 3) (q := 2) (by decide) (by decide) X
  omega

/-- Exact signed band values at the 32 positive cutoffs below the external range. -/
theorem small_band_values :
    (List.range 32).map (fun n => band 6 (n + 1)) =
      [1, 0, 0, 0, -1, -1, -2, -2, -2, -1, -2, -2, -3, -2, -2, -2,
       -3, -3, -4, -4, -4, -3, -4, -4, -4, -3, -3, -3, -4, -4, -5, -5] := by
  decide +kernel

/-- On the small cutoffs the stronger constant 1 suffices, including at zero. -/
theorem small_band_bound {X : ℕ} (hX : X ≤ 32) :
    |(band 6 X : ℝ)| ≤ Real.sqrt X := by
  have checked : ∀ n : Fin 33, (band 6 n.val)^2 ≤ (n.val : ℤ) := by
    decide +kernel
  have h := checked ⟨X, by omega⟩
  change (band 6 X)^2 ≤ (X : ℤ) at h
  have hs : ((band 6 X : ℝ))^2 ≤ (X : ℝ) := by exact_mod_cast h
  refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  simpa only [sq_abs, Real.sq_sqrt (Nat.cast_nonneg X)] using hs

private theorem sqrt_third_le (X : ℕ) :
    Real.sqrt (↑(X / 3 : ℕ) : ℝ) ≤ (231 / 400 : ℝ) * Real.sqrt X := by
  have hnat : (X / 3) * 3 ≤ X := Nat.div_mul_le_self X 3
  have hcast : (↑(X / 3 : ℕ) : ℝ) * 3 ≤ (X : ℝ) := by exact_mod_cast hnat
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith [Nat.cast_nonneg (α := ℝ) X]

/-- Transfer the finite Hurst input to the actual prime-to-six dyadic band. -/
theorem band_bound (hurst : HurstFiniteMertens) {X : ℕ} (hX : X ≤ 10^16) :
    |(band 6 X : ℝ)| ≤ (1352 / 1000 : ℝ) * Real.sqrt X := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hsmall : X ≤ 32
    · exact (small_band_bound hsmall).trans (by nlinarith [Real.sqrt_nonneg (X : ℝ)])
    · have hm := hurst X (by omega) hX
      have hthird := ih (X / 3) (by omega) (le_trans (Nat.div_le_self _ _) hX)
      have heq : (band 6 X : ℝ) = (mertens X : ℝ) + (band 6 (X / 3) : ℝ) := by
        have h := mertens_eq_band_sub X
        exact_mod_cast (show band 6 X = mertens X + band 6 (X / 3) by omega)
      rw [heq]
      calc
        _ ≤ |(mertens X : ℝ)| + |(band 6 (X / 3) : ℝ)| := abs_add_le _ _
        _ ≤ (571 / 1000 : ℝ) * Real.sqrt X +
              (1352 / 1000 : ℝ) * Real.sqrt (↑(X / 3 : ℕ) : ℝ) := add_le_add hm hthird
        _ ≤ (1352 / 1000 : ℝ) * Real.sqrt X := by
          nlinarith [sqrt_third_le X, Real.sqrt_nonneg (X : ℝ)]

private theorem c_abs_le_one (n : ℕ) : |c n| ≤ 1 := by
  change |if n.Coprime 6 then moebius n else 0| ≤ 1
  split <;> first | exact abs_moebius_le_one | norm_num

private theorem interior_lower_eq (B : ℕ) : interiorLower B = B^2 / 2 + B := by
  unfold interiorLower
  rw [show (B + 1)^2 = B^2 + B * 2 + 1 by ring]
  omega

private theorem band_eq_sum (X : ℕ) : band 6 X = ∑ n ∈ Ioc (X / 2) X, c n := by
  simp only [band, interval, sum_filter]
  exact sum_congr rfl fun n _ => by
    change (if Nat.Coprime 6 n then moebius n else 0) =
      (if Nat.Coprime n 6 then moebius n else 0)
    by_cases hn : Nat.Coprime n 6
    · rw [ite_eq_left hn, ite_eq_left hn.symm]
    · rw [ite_eq_right hn, ite_eq_right (fun h => hn h.symm)]

/-- Dropping the lower strip from the band removes at most B unit weights. -/
theorem common_interior_sub_band (B : ℕ) :
    |(∑ n ∈ Ioc (interiorLower B) (B^2), c n) - band 6 (B^2)| ≤ (B : ℤ) := by
  have hlo : B^2 / 2 ≤ interiorLower B := by rw [interior_lower_eq]; omega
  have hhi : interiorLower B ≤ B^2 := by
    by_cases h : 2 ≤ B
    · have hmul : B * 2 ≤ B^2 := by simpa [pow_two] using Nat.mul_le_mul_left B h
      rw [interior_lower_eq]
      omega
    · have hs : B = 0 ∨ B = 1 := by omega
      rcases hs with rfl | rfl <;> decide
  have hsplit := sum_Ioc_consecutive (fun n => c n) hlo hhi
  rw [band_eq_sum, ← hsplit]
  rw [show (∑ n ∈ Ioc (interiorLower B) (B^2), c n) -
    ((∑ n ∈ Ioc (B^2 / 2) (interiorLower B), c n) +
      ∑ n ∈ Ioc (interiorLower B) (B^2), c n) =
    -(∑ n ∈ Ioc (B^2 / 2) (interiorLower B), c n) by abel, abs_neg]
  calc
    _ ≤ ∑ n ∈ Ioc (B^2 / 2) (interiorLower B), |c n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc (B^2 / 2) (interiorLower B), (1 : ℤ) :=
      sum_le_sum fun n _ => c_abs_le_one n
    _ = (B : ℤ) := by simp [interior_lower_eq]

/-- Finite bound for the actual signed common interior on square shells up to B = 10^8. -/
theorem common_interior_bound (hurst : HurstFiniteMertens) {B : ℕ} (hB : B ≤ 10^8) :
    |((∑ n ∈ Ioc (interiorLower B) (B^2), c n : ℤ) : ℝ)| ≤ (2352 / 1000 : ℝ) * B := by
  have hsq : B^2 ≤ 10^16 := by
    simpa only [show (10^8 : ℕ)^2 = 10^16 by decide] using Nat.pow_le_pow_left hB 2
  have hband := band_bound hurst hsq
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg B)] at hband
  let S : ℝ := ((∑ n ∈ Ioc (interiorLower B) (B^2), c n : ℤ) : ℝ)
  change |S| ≤ _
  have hdiff : |S - (band 6 (B^2) : ℝ)| ≤ (B : ℝ) := by
    unfold S
    exact_mod_cast common_interior_sub_band B
  calc
    |S| ≤ |S - (band 6 (B^2) : ℝ)| + |(band 6 (B^2) : ℝ)| := by
      have h := abs_add_le (S - (band 6 (B^2) : ℝ)) (band 6 (B^2) : ℝ)
      rwa [show S - (band 6 (B^2) : ℝ) + (band 6 (B^2) : ℝ) = S by ring] at h
    _ ≤ (B : ℝ) + (1352 / 1000 : ℝ) * B := add_le_add hdiff hband
    _ = (2352 / 1000 : ℝ) * B := by ring

end FiniteHurstTransfer
