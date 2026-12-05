import FirstSampleChiNumeric
import FirstSampleEulerFactor
import FirstSamplePrefix

/-! Exact assembly of the first sample from four finite-sum enclosure certificates. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample

open Complex FirstPanel FirstSampleContour FirstSampleChi FirstSampleEndpoint

def directSumCenter : ℂ := ⟨0.5875442868327698, 0.0983657933600666⟩
def reflectedSumCenter : ℂ := ⟨6911.4771857970743943, 569.5581463677182702⟩
def directGridCenter : ℂ := ⟨-0.000000022189571400723464, -0.000000007334113232380817⟩
def reflectedGridCenter : ℂ := ⟨-5.6885946686430066, -1.8801983950206365⟩
private def factorCenter : ℂ := ⟨1.23529094008575, -0.114713747584625⟩

def firstDirectSumDisk : Prop := ‖rsSum s₀ rsN - directSumCenter‖ ≤ (1 / 10^13 : ℝ)
def firstReflectedSumDisk : Prop :=
  ‖rsSum reflectedSample rsN - reflectedSumCenter‖ ≤ (1 / 10^13 : ℝ)
def firstDirectGridDisk : Prop :=
  ‖contourGrid directSample - directGridCenter‖ ≤ (1 / 10^13 : ℝ)
def firstReflectedGridDisk : Prop :=
  ‖contourGrid reflectedSample - reflectedGridCenter‖ ≤ (1 / 10^13 : ℝ)

private def reflectedCenterDifference : ℂ := star (reflectedSumCenter - reflectedGridCenter)
private def unweightedCenter : ℂ :=
  directSumCenter - directGridCenter + chiCenter * reflectedCenterDifference

private theorem euler_center_disk :
    ‖eulerThree s₀ - factorCenter‖ ≤ (2 / 10^13 : ℝ) := by
  obtain ⟨hr₁, hr₂, hi₁, hi₂⟩ := eulerThree_firstSample_box
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, factorCenter]
  have hR : |(eulerThree s₀).re - 1.23529094008575| ≤ (5 / 10^14 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hI : |(eulerThree s₀).im - (-0.114713747584625)| ≤ (75 / 10^15 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

private theorem euler_norm_for_disk : ‖eulerThree s₀‖ ≤ 2 := by
  obtain ⟨hr₁, hr₂, hi₁, hi₂⟩ := eulerThree_firstSample_box
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  linarith

private theorem exact_unweighted_sum :
    rsMain s₀ rsN + gridCorrection =
      rsSum s₀ rsN - contourGrid directSample +
        chi s₀ * star (rsSum reflectedSample rsN - contourGrid reflectedSample) := by
  rw [rsMain, sample_eq_reflected_sample, gridCorrection, ← sample_eq_direct_sample]
  rw [star_sub]
  rw [show starRingEnd ℂ (rsSum reflectedSample rsN) = star (rsSum reflectedSample rsN) by rfl]
  ring

theorem firstSampleFiniteDisk_of_four_disks (hd : firstDirectSumDisk) (hr : firstReflectedSumDisk)
    (hgd : firstDirectGridDisk) (hgr : firstReflectedGridDisk) : firstSampleFiniteDisk := by
  unfold firstDirectSumDisk at hd
  unfold firstReflectedSumDisk at hr
  unfold firstDirectGridDisk at hgd
  unfold firstReflectedGridDisk at hgr
  let P := rsSum s₀ rsN - contourGrid directSample
  let R := star (rsSum reflectedSample rsN - contourGrid reflectedSample)
  let P₀ := directSumCenter - directGridCenter
  let R₀ := reflectedCenterDifference
  have hR₀ : ‖R₀‖ ≤ 8000 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [R₀, reflectedCenterDifference, reflectedSumCenter, reflectedGridCenter,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.star_def]
  have hZ₀ : ‖unweightedCenter‖ ≤ 1 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [unweightedCenter, reflectedCenterDifference, directSumCenter, directGridCenter,
      reflectedSumCenter, reflectedGridCenter, chiCenter, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def]
  have hC₀ : ‖factorCenter * unweightedCenter - boxCenter‖ ≤ (1 / 10^12 : ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [factorCenter, boxCenter, unweightedCenter, reflectedCenterDifference, directSumCenter,
      directGridCenter, reflectedSumCenter, reflectedGridCenter, chiCenter, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def]
  have hP : ‖P - P₀‖ ≤ (2 / 10^13 : ℝ) := by
    change ‖rsSum s₀ rsN - contourGrid directSample - (directSumCenter - directGridCenter)‖ ≤ _
    rw [show rsSum s₀ rsN - contourGrid directSample - (directSumCenter - directGridCenter) =
      (rsSum s₀ rsN - directSumCenter) - (contourGrid directSample - directGridCenter) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hR : ‖R - R₀‖ ≤ (2 / 10^13 : ℝ) := by
    change ‖star (rsSum reflectedSample rsN - contourGrid reflectedSample) -
      star (reflectedSumCenter - reflectedGridCenter)‖ ≤ _
    rw [← star_sub, norm_star]
    rw [show rsSum reflectedSample rsN - contourGrid reflectedSample -
        (reflectedSumCenter - reflectedGridCenter) =
      (rsSum reflectedSample rsN - reflectedSumCenter) -
        (contourGrid reflectedSample - reflectedGridCenter) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hZ : ‖P + chi s₀ * R - unweightedCenter‖ ≤ (5 / 10^13 : ℝ) := by
    change ‖P + chi s₀ * R - (P₀ + chiCenter * R₀)‖ ≤ _
    rw [show P + chi s₀ * R - (P₀ + chiCenter * R₀) =
      (P - P₀) + (chi s₀ * (R - R₀) + (chi s₀ - chiCenter) * R₀) by ring]
    refine (norm_add_le _ _).trans (add_le_add hP (norm_add_le _ _)) |>.trans ?_
    rw [norm_mul, norm_mul]
    have hχR := mul_le_mul chi_s₀_norm_le_one hR (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hδR := mul_le_mul first_sample_chi_complex_disk hR₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 10^21)
    linarith
  unfold firstSampleFiniteDisk
  rw [exact_unweighted_sum]
  change ‖eulerThree s₀ * (P + chi s₀ * R) - boxCenter‖ ≤ _
  rw [show eulerThree s₀ * (P + chi s₀ * R) - boxCenter =
    (eulerThree s₀ * ((P + chi s₀ * R) - unweightedCenter) +
     (eulerThree s₀ - factorCenter) * unweightedCenter) + (factorCenter * unweightedCenter - boxCenter) by ring]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hC₀) |>.trans ?_
  rw [norm_mul, norm_mul]
  have h₁ := mul_le_mul euler_norm_for_disk hZ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have h₂ := mul_le_mul euler_center_disk hZ₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 / 10^13)
  linarith

theorem firstSampleBox_of_four_disks (hd : firstDirectSumDisk) (hr : firstReflectedSumDisk)
    (hgd : firstDirectGridDisk) (hgr : firstReflectedGridDisk) : firstSampleBox :=
  firstSampleBox_of_finiteDisk (firstSampleFiniteDisk_of_four_disks hd hr hgd hgr)

end FVLT.PhaseAwarePanels.FirstSample
