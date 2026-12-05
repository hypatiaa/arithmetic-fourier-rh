import FirstSampleGridBlocks

/-! A block crossing the saddle, for both actual contour integrands. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample.Grid

open Enclosure

theorem direct_central_grid_block :
    ‖gridRange (61 / 50) 760 776 -
      (⟨-0.00000044330249897868254, 0.00000039155220226202716⟩ : ℂ)‖ ≤
      (1 / 10^15 : ℝ) := by
  have h := firstGridBlockNear% 0 760 776
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (61 / 50) 760 776).re - (-0.00000044330249897868254)| ≤ (5 / 10^16 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hI : |(gridRange (61 / 50) 760 776).im - 0.00000039155220226202716| ≤ (5 / 10^16 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

theorem reflected_central_grid_block :
    ‖gridRange (-11 / 50) 760 776 -
      (⟨-113.646549364677596226, 100.379667406777290282⟩ : ℂ)‖ ≤ (1 / 10^15 : ℝ) := by
  have h := firstGridBlockNear% 1 760 776
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (-11 / 50) 760 776).re - (-113.646549364677596226)| ≤ (5 / 10^16 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hI : |(gridRange (-11 / 50) 760 776).im - 100.379667406777290282| ≤ (5 / 10^16 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

end FVLT.PhaseAwarePanels.FirstSample.Grid
