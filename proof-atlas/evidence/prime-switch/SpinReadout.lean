import FactorSearch
import FourierHelix

namespace SpinReadout

/-- In the original positive tooth, the spin `s` multiplies the real label `k`. -/
theorem unit_tooth_exp (N k s : ℝ) :
    FourierHelix.tooth N 0 k 1 s 1 =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) * (s : ℂ) / (N : ℂ)) := by
  simp only [FourierHelix.tooth, FourierHelix.label, mul_zero, one_mul, zero_add,
    FourierHelix.phase, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div]
  congr 1
  ring

/-- The same tooth is the original GeoGebra `z₂` at zero carrier and unit amplitude. -/
theorem source_positive_tooth (N k s : ℝ) :
    FourierHelix.Oracle.z₂ N 0 k 1 s = FourierHelix.tooth N 0 k 1 s 1 := by
  simp [FourierHelix.Oracle.z₂, FourierHelix.Oracle.sourcePhase_eq,
    FourierHelix.tooth, FourierHelix.label]

/-- Natural spin uses the original phase at shell `2N` and stride `k*s`. -/
theorem unit_tooth_eq_double_shell {N : ℕ} (hN : 0 < N) (k s : ℕ) :
    FourierHelix.tooth (N : ℝ) 0 (k : ℝ) 1 (s : ℝ) 1 =
      FactorSearch.toothPhase (2 * N) (k * s) := by
  rw [unit_tooth_exp, FactorSearch.toothPhase]
  congr 1
  push_cast
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNc]

/-- The least return order of the original unit tooth at natural spin. -/
theorem unit_tooth_order {N : ℕ} (hN : 0 < N) (k s : ℕ) :
    orderOf (FourierHelix.tooth (N : ℝ) 0 (k : ℝ) 1 (s : ℝ) 1) =
      (2 * N) / Nat.gcd (2 * N) (k * s) := by
  rw [unit_tooth_eq_double_shell hN]
  exact FactorSearch.exact_tooth_order (Nat.mul_pos (by decide) hN) (k * s)

/-- At spin two the unit tooth is exactly the original factor-search phase. -/
theorem unit_tooth_spin_two (N k : ℕ) :
    FourierHelix.tooth (N : ℝ) 0 (k : ℝ) 1 2 1 = FactorSearch.toothPhase N k := by
  rw [unit_tooth_exp, FactorSearch.toothPhase]
  congr 1
  push_cast
  ring

/-- Evaluating the spin-two tooth at the factorial stride recovers the original probe. -/
theorem unit_tooth_probe {N : ℕ} (hN : 0 < N) (j : ℕ) :
    orderOf (FourierHelix.tooth (N : ℝ) 0 (FactorSearch.stride N j : ℝ) 1 2 1) =
      FactorSearch.probe N j := by
  rw [unit_tooth_spin_two]
  exact FactorSearch.exact_tooth_order hN (FactorSearch.stride N j)

end SpinReadout
