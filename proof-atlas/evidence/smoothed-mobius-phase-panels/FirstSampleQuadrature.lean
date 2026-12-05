import Zeta.Gamma.Stirling

/-! Explicit Euler–Maclaurin budgets for the 1/128 first-sample grid. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSampleQuadrature

open scoped Interval Nat Real
open Complex

private theorem six_le_two_pi_pow (k : ℕ) : (6 : ℝ)^k ≤ (2 * π)^k :=
  pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d6]) k

private theorem abs_bernoulli_upper {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernoulliFun k x| ≤ 4 * (k ! : ℝ) / 6^k := by
  apply (Complex.Stirling.abs_bernoulliFun_le hk hx).trans
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (six_le_two_pi_pow k)

/-- The integral remainder on the scaled grid. The derivative hypothesis is
the explicit radius-16 Cauchy bound for the scaled contour integrand. -/
theorem scaled_grid_integral_remainder (g : ℝ → ℂ)
    (hder : ∀ x ∈ Set.uIcc (-768 : ℝ) 768,
      ‖iteratedDeriv 48 g x‖ ≤ (10^15 : ℝ) * (48 ! : ℝ) / 16^48) :
    (1 / 128 : ℝ) * ‖eulerMaclaurinRemainder 48 g (-768) 768‖ < 43 / 10^19 := by
  have hbound : ∀ x ∈ Ι (-768 : ℝ) 768,
      ‖bernoulliFun 48 (Int.fract x) • iteratedDeriv 48 g x‖
        ≤ (4 * (48 ! : ℝ) / 6^48) * (10^15 * (48 ! : ℝ) / 16^48) := by
    intro x hx
    have hB := abs_bernoulli_upper (k := 48) (by norm_num)
      (Set.mem_Icc.mpr ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩)
    have hG := hder x (Set.uIoc_subset_uIcc hx)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hB hG (norm_nonneg _) (by positivity)
  have hJ := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [eulerMaclaurinRemainder, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_one, one_pow, abs_of_nonneg (by positivity : 0 ≤ (48 ! : ℝ))]
  calc
    _ ≤ (1 / 128 : ℝ) * (1 / (48 ! : ℝ)) *
          ((4 * (48 ! : ℝ) / 6^48) * (10^15 * (48 ! : ℝ) / 16^48) * |(768 - (-768) : ℝ)|) := by
      rw [mul_assoc]
      gcongr
    _ < _ := by norm_num [Nat.factorial]

end FVLT.PhaseAwarePanels.FirstSampleQuadrature
