import FirstSampleAnalytic
import Enclosure.BinarySplit.Tactic.Enclosures

/-! Kernel-checked elementary Euler factor at the first panel sample. -/

open Lean Elab Term Meta
open BSN

elab "firstSampleCosNear%" : term => do
  let lg ← mkLogNear 3 (10^30)
  let phase ← mulNear (← mkConstNear 12000701331193 4) lg
  return (← mkCosImageNear phase (10^18)).proof

elab "firstSampleSinNear%" : term => do
  let lg ← mkLogNear 3 (10^30)
  let phase ← mulNear (← mkConstNear 12000701331193 4) lg
  return (← mkSinImageNear phase (10^18)).proof

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstSample

open FirstPanel

def factorAngle : ℝ := (12000701331193 / 4) * Real.log 3

def factorAmp : ℝ := (3 : ℝ) ^ (-(61 / 50 : ℝ))

private theorem cos_bounds :
    (0.89886223792757 : ℝ) ≤ -Real.cos factorAngle ∧
    -Real.cos factorAngle ≤ 0.89886223792760 := by
  have ⟨hl, hu⟩ := abs_le.mp (firstSampleCosNear%)
  norm_num [Enclosure.sfrac] at hl hu
  unfold factorAngle
  constructor <;> linarith

private theorem sin_bounds :
    (0.43823130562273 : ℝ) ≤ -Real.sin factorAngle ∧
    -Real.sin factorAngle ≤ 0.43823130562277 := by
  have ⟨hl, hu⟩ := abs_le.mp (firstSampleSinNear%)
  norm_num [Enclosure.sfrac] at hl hu
  unfold factorAngle
  constructor <;> linarith

private theorem amp_bounds :
    (0.26176529634644 : ℝ) ≤ factorAmp ∧ factorAmp ≤ 0.26176529634645 := by
  have ha : 0 ≤ factorAmp := by unfold factorAmp; positivity
  have hpow : factorAmp ^ (50 : ℕ) = ((3 : ℝ)^ (61 : ℕ))⁻¹ := by
    rw [factorAmp, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (3 : ℝ))]
    rw [show (-(61 / 50 : ℝ)) * ((50 : ℕ) : ℝ) = ((-61 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  constructor
  · by_contra! hf
    have h := pow_le_pow_left₀ ha hf.le 50
    rw [hpow] at h
    norm_num at h
  · by_contra! hf
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.26176529634645) hf.le 50
    rw [hpow] at h
    norm_num at h

private theorem exp_neg_re_log : Real.exp (-((61 / 50 : ℝ) * Real.log 3)) = factorAmp := by
  unfold factorAmp
  rw [Real.rpow_def_of_pos (by norm_num)]
  congr 1
  ring

/-- Actual numerical rectangle for the elementary mod-three factor.
Its trigonometric and rational-power bounds are checked in Lean. -/
theorem eulerThree_firstSample_box :
    (1.23529094008570 : ℝ) ≤ (eulerThree s₀).re ∧
    (eulerThree s₀).re ≤ 1.23529094008580 ∧
    (-0.11471374758470 : ℝ) ≤ (eulerThree s₀).im ∧
    (eulerThree s₀).im ≤ -0.11471374758455 := by
  have hlog : Complex.log (3 : ℂ) = (Real.log 3 : ℝ) := by simp
  have hexp : (3 : ℂ)^(-s₀) =
      Complex.exp ⟨-(61 / 50 : ℝ) * Real.log 3, -factorAngle⟩ := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog]
    congr 1
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im, zero_mul, sub_zero, add_zero,
        sample_re, sample_im, factorAngle] <;> ring
  have hRe : (eulerThree s₀).re = 1 + factorAmp * (-Real.cos factorAngle) := by
    rw [eulerThree, hexp]
    simp [Complex.exp_re, exp_neg_re_log, Real.cos_neg, sub_eq_add_neg]
  have hIm : (eulerThree s₀).im = -(factorAmp * (-Real.sin factorAngle)) := by
    rw [eulerThree, hexp]
    simp [Complex.exp_im, exp_neg_re_log, Real.sin_neg]
  have ah := amp_bounds
  have ch := cos_bounds
  have sh := sin_bounds
  have crelo := mul_le_mul ah.1 ch.1 (by norm_num) (by linarith [ah.1])
  have crehi := mul_le_mul ah.2 ch.2 (by linarith [ch.1]) (by norm_num)
  have cimlo := mul_le_mul ah.1 sh.1 (by norm_num) (by linarith [ah.1])
  have cimhi := mul_le_mul ah.2 sh.2 (by linarith [sh.1]) (by norm_num)
  rw [hRe,hIm]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- A rational enclosure target for the remaining high-height zeta value. -/
def zetaSampleBox : Prop :=
  0.5875248674444 ≤ (riemannZeta s₀).re ∧ (riemannZeta s₀).re ≤ 0.5875248674446 ∧
  0.0983846425384 ≤ (riemannZeta s₀).im ∧ (riemannZeta s₀).im ≤ 0.0983846425386

/-- The checked Euler factor transfers an enclosure of the zeta sample to the
original principal-character box. -/
theorem firstSampleBox_of_zetaSampleBox (hz : zetaSampleBox) : firstSampleBox := by
  rcases eulerThree_firstSample_box with ⟨har, hbr, hai, hbi⟩
  rcases hz with ⟨hcr, hdr, hci, hdi⟩
  have hReL := mul_le_mul har hcr (by norm_num) (by linarith)
  have hReU := mul_le_mul hbr hdr (by linarith) (by norm_num)
  have hImL := mul_le_mul
    (by linarith : (0.11471374758455 : ℝ) ≤ -(eulerThree s₀).im) hci
    (by norm_num) (by linarith)
  have hImU := mul_le_mul
    (by linarith : -(eulerThree s₀).im ≤ (0.11471374758470 : ℝ)) hdi
    (by linarith) (by norm_num)
  have hCrossL := mul_le_mul har hci (by norm_num) (by linarith)
  have hCrossU := mul_le_mul hbr hdi (by linarith) (by norm_num)
  have hCross2L := mul_le_mul
    (by linarith : (0.11471374758455 : ℝ) ≤ -(eulerThree s₀).im) hcr
    (by norm_num) (by linarith)
  have hCross2U := mul_le_mul
    (by linarith : -(eulerThree s₀).im ≤ (0.11471374758470 : ℝ)) hdr
    (by linarith) (by norm_num)
  change (7370502168 : ℝ) / 10000000000 ≤ (eulerThree s₀ * riemannZeta s₀).re ∧
    (eulerThree s₀ * riemannZeta s₀).re ≤ (7370502169 : ℝ) / 10000000000 ∧
    (541364782 : ℝ) / 10000000000 ≤ (eulerThree s₀ * riemannZeta s₀).im ∧
    (eulerThree s₀ * riemannZeta s₀).im ≤ (541364783 : ℝ) / 10000000000
  rw [Complex.mul_re, Complex.mul_im]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end FVLT.PhaseAwarePanels.FirstSample
