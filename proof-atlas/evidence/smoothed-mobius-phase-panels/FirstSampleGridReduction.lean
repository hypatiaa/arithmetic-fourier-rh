import FirstSampleAnalytic
import FirstSampleChi

/-! Match the Scout contour budget to the original first sample box. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample

open Complex Zeta.RiemannSiegel
open FirstPanel FirstSampleContour FirstSampleChi

theorem sample_eq_direct_sample : s₀ = directSample := by
  apply Complex.ext
  · rw [sample_re]
    rfl
  · rw [sample_im]
    rfl

theorem sample_eq_reflected_sample : starRingEnd ℂ (1 - s₀) = reflectedSample := by
  apply Complex.ext
  · norm_num [Complex.sub_re, sample_re, reflectedSample]
  · simp [Complex.sub_im, sample_im, reflectedSample, sampleHeight]

theorem chi_s₀_norm_le_one : ‖chi s₀‖ ≤ 1 := by
  rw [sample_eq_direct_sample]
  exact first_sample_chi_norm_le_one

theorem chi_s₀_norm_bound : ‖chi s₀‖ ≤ 250000 :=
  chi_s₀_norm_le_one.trans (by norm_num)

theorem firstSample_weighted_grid_error :
    ‖eulerThree s₀ * (rsTail s₀ rsN - gridCorrection)‖ ≤ (32 / 10^18 : ℝ) := by
  have hcross : ((rsN : ℕ) : ℝ) + 1 / 2 = crossing := by norm_num [rsN, crossing]
  rw [eulerThree, rsTail, hcross, mirrorContourIntegral, sample_eq_reflected_sample,
    sample_eq_direct_sample]
  exact first_sample_weighted_contour_error

/-- The remaining finite enclosure at the actual sample, with exact contour grid correction. -/
def firstSampleFiniteDisk : Prop :=
    ‖eulerThree s₀ * (rsMain s₀ rsN + gridCorrection) - boxCenter‖ ≤
      (1 / (2 * 10^11) : ℝ)

theorem firstSampleBox_of_finiteDisk (h : firstSampleFiniteDisk) : firstSampleBox :=
  firstSampleBox_of_rs_enclosures (firstSample_weighted_grid_error.trans (by norm_num)) h

end FVLT.PhaseAwarePanels.FirstSample
