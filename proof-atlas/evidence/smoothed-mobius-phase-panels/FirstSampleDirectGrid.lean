import FirstSampleGridOuter

/-! Grid certificate for the direct contour. Block centers are rational. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample.Grid.direct

open Complex Enclosure FirstSampleContour FirstSampleEndpoint

private def center0 : ℂ := ⟨36723 / 10^18, -33433 / 10^18⟩

private theorem block0 :
    ‖gridRange (61 / 50) 512 640 - center0‖ ≤ (2 / 10^14 : ℝ) := by
  have h := firstGridBlockNear% 0 512 640
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (61 / 50) 512 640).re - (36723 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hI : |(gridRange (61 / 50) 512 640).im - (-33433 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

private def center1 : ℂ := ⟨-943614561897 / 10^18, 483260498989 / 10^18⟩

private theorem block1 :
    ‖gridRange (61 / 50) 640 768 - center1‖ ≤ (2 / 10^14 : ℝ) := by
  have h := firstGridBlockNear% 0 640 768
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (61 / 50) 640 768).re - (-943614561897 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hI : |(gridRange (61 / 50) 640 768).im - (483260498989 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

private def center2 : ℂ := ⟨-945901333813 / 10^18, 467488881770 / 10^18⟩

private theorem block2 :
    ‖gridRange (61 / 50) 768 896 - center2‖ ≤ (2 / 10^14 : ℝ) := by
  have h := firstGridBlockNear% 0 768 896
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (61 / 50) 768 896).re - (-945901333813 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hI : |(gridRange (61 / 50) 768 896).im - (467488881770 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

private def center3 : ℂ := ⟨42467 / 10^18, -24552 / 10^18⟩

private theorem block3 :
    ‖gridRange (61 / 50) 896 1024 - center3‖ ≤ (2 / 10^14 : ℝ) := by
  have h := firstGridBlockNear% 0 896 1024
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (61 / 50) 896 1024).re - (42467 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hI : |(gridRange (61 / 50) 896 1024).im - (-24552 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

private def rawCenter : ℂ := (center0 + center1) + (center2 + center3)

private theorem central_range_disk :
    ‖gridRange (61 / 50) 512 1024 - rawCenter‖ ≤ (8 / 10^14 : ℝ) := by
  have hL := gridRange_join_disk (by norm_num : (512 : ℕ) ≤ 640)
    (by norm_num : (640 : ℕ) ≤ 768) block0 block1
  have hR := gridRange_join_disk (by norm_num : (768 : ℕ) ≤ 896)
    (by norm_num : (896 : ℕ) ≤ 1024) block2 block3
  have h := gridRange_join_disk (by norm_num : (512 : ℕ) ≤ 768)
    (by norm_num : (768 : ℕ) ≤ 1024) hL hR
  exact h.trans (by norm_num)

private theorem full_range_disk :
    ‖gridRange directSample.re 0 1537 - rawCenter‖ ≤ (1 / 10^12 : ℝ) := by
  have hL : ‖gridRange directSample.re 0 512 - 0‖ ≤ (512 / 10^17 : ℝ) := by
    have h := gridRange_outer_bound (s := directSample) rfl (by norm_num [directSample])
      (a := 0) (b := 512) (by norm_num) (fun i hi => Or.inl (Finset.mem_Ico.mp hi).2.le)
    simpa [div_eq_mul_inv] using h
  have hR : ‖gridRange directSample.re 1024 1537 - 0‖ ≤ (513 / 10^17 : ℝ) := by
    have h := gridRange_outer_bound (s := directSample) rfl (by norm_num [directSample])
      (a := 1024) (b := 1537) (by norm_num) (fun i hi => Or.inr (Finset.mem_Ico.mp hi).1)
    simpa [div_eq_mul_inv] using h
  have hC : ‖gridRange directSample.re 512 1024 - rawCenter‖ ≤ (8 / 10^14 : ℝ) :=
    central_range_disk
  have hCR := gridRange_join_disk (by norm_num : (512 : ℕ) ≤ 1024)
    (by norm_num : (1024 : ℕ) ≤ 1537) hC hR
  have h := gridRange_join_disk (by norm_num : (0 : ℕ) ≤ 512)
    (by norm_num : (512 : ℕ) ≤ 1537) hL hCR
  simp only [add_zero, zero_add] at h
  exact h.trans (by norm_num)

theorem certifiedGridDisk : firstDirectGridDisk := by
  have h := contourGrid_of_range_disk (s := directSample) rfl
    (by norm_num [directSample]) (by norm_num [directSample]) full_range_disk
  have hC : ‖(1 + I) * ((1 / 128 : ℝ) • rawCenter) - directGridCenter‖ ≤ (1 / 10^15 : ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [directGridCenter, rawCenter, center0, center1, center2, center3, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im]
  unfold firstDirectGridDisk
  rw [show contourGrid directSample - directGridCenter =
    (contourGrid directSample - (1 + I) * ((1 / 128 : ℝ) • rawCenter)) +
      ((1 + I) * ((1 / 128 : ℝ) • rawCenter) - directGridCenter) by ring]
  exact (norm_add_le _ _).trans ((add_le_add h hC).trans (by norm_num))

end FVLT.PhaseAwarePanels.FirstSample.Grid.direct
