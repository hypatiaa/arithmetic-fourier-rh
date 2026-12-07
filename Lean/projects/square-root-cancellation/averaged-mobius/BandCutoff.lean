import AveragedBandDefinitions
import QuotientStrictCutoff
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Sqrt

open Finset

namespace MobiusBand

/-- A single pair cutoff works throughout the interval of averaging. -/
noncomputable def pairCutoff (x : ℝ) : ℕ := ⌊Real.sqrt (2 * x)⌋₊

noncomputable def realCount (x : ℝ) : ℝ := (QuotientInterior.coprimeCount ⌊x⌋₊ : ℝ)

theorem pairCutoff_cast_le_sqrt (x : ℝ) : (pairCutoff x : ℝ) ≤ Real.sqrt (2*x) :=
  Nat.floor_le (Real.sqrt_nonneg _)

private theorem cutoff_assumptions {x t : ℝ} (hx : 8 ≤ x) (ht : x ≤ t)
    (ht' : t ≤ 2*x) :
    pairCutoff x ≤ ⌊t / 2⌋₊ ∧ ⌊t / 2⌋₊ ≤ ⌊t⌋₊ ∧ ⌊t⌋₊ < (pairCutoff x + 1)^2 := by
  have hx0 : 0 ≤ x := by linarith
  have ht0 : 0 ≤ t := hx0.trans ht
  have hs : Real.sqrt (2*x) ≤ x / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  have hlarge : Real.sqrt (2*x) < (pairCutoff x : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2x : 2*x < ((pairCutoff x : ℝ) + 1)^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 2*x by positivity)]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hlarge
  refine ⟨(Nat.le_floor_iff (by positivity)).mpr
    ((pairCutoff_cast_le_sqrt x).trans (hs.trans (by linarith))), Nat.floor_mono (by linarith), ?_⟩
  exact (Nat.floor_lt (by positivity)).mpr (by push_cast; exact ht'.trans_lt h2x)

/-- The real cutoff form of the exact signed convolution, with the inclusive
integer floor at each upper endpoint. -/
theorem V_eq_realCount {x t : ℝ} (hx : 8 ≤ x) (ht : x ≤ t) (ht' : t ≤ 2*x) :
    V t = -(∑ a ∈ Icc 1 (pairCutoff x), ∑ b ∈ Icc 1 (pairCutoff x),
      (QuotientInterior.c a : ℝ) * (QuotientInterior.c b : ℝ) *
      (realCount (t / (a*b : ℕ)) - realCount ((t / 2) / (a*b : ℕ)))) := by
  obtain ⟨hl, hle, hh⟩ := cutoff_assumptions hx ht ht'
  have h := interval_eq_signed_divisor_pairs_strict hl hle hh
  unfold V realCount
  simp only [Nat.floor_div_natCast]
  exact_mod_cast h

theorem abs_restricted_moebius_le_one (n : ℕ) : |(QuotientInterior.c n : ℝ)| ≤ 1 := by
  change |((if n.Coprime 6 then ArithmeticFunction.moebius n else 0 : ℤ) : ℝ)| ≤ 1
  split
  · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  · norm_num

end MobiusBand
