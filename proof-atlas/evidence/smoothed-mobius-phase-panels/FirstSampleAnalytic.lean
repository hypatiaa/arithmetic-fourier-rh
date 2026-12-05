import FirstPhasePanel
import Zeta.RiemannSiegel.Siegel
import Zeta.RiemannSiegel.Shift
import Zeta.EulerMaclaurin.ErrorBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Unconditional reductions for the first high-height sample. The two short
Riemann–Siegel sums retain the shifted contour term. No numeric sample is
assumed by any of the analytic identities. -/

open scoped BigOperators
noncomputable section
namespace FVLT.PhaseAwarePanels.FirstSample

open FirstPanel Zeta.RiemannSiegel

def s₀ : ℂ := samplePoint 0

def eulerThree (s : ℂ) : ℂ := 1 - (3 : ℂ) ^ (-s)

def boxCenter : ℂ := ⟨737050216880 / 10^12, 54136478228 / 10^12⟩

theorem sample_re : s₀.re = 61 / 50 := by
  simp [s₀, samplePoint_zero]

theorem sample_im : s₀.im = 12000701331193 / 4 := by
  norm_num [s₀, samplePoint_zero, height]

/-- The exact sample box follows from a radius-10⁻¹¹ complex disk. -/
theorem firstSampleBox_of_disk
    (h : ‖principalThree s₀ - boxCenter‖ ≤ (1 / 10^11 : ℝ)) : firstSampleBox := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans h)
  simp only [s₀, Complex.sub_re, Complex.sub_im, boxCenter] at hr hi
  unfold firstSampleBox
  exact ⟨by linarith [hr.1], by linarith [hr.2], by linarith [hi.1], by linarith [hi.2]⟩

def rsN : ℕ := 691008

/-- The two short sums have the correct saddle length at the actual sample. -/
theorem rsN_square_bounds :
    (rsN : ℝ)^2 ≤ s₀.im / (2 * Real.pi) ∧
      s₀.im / (2 * Real.pi) < ((rsN : ℝ) + 1)^2 := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [le_div_iff₀ hp, div_lt_iff₀ hp, sample_im]
  unfold rsN
  constructor
  · nlinarith [Real.pi_lt_d6]
  · nlinarith [Real.pi_gt_d6]

def rsSum (s : ℂ) (N : ℕ) : ℂ := ∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-s)

def rsMain (s : ℂ) (N : ℕ) : ℂ :=
  rsSum s N + Complex.chi s * (starRingEnd ℂ) (rsSum ((starRingEnd ℂ) (1 - s)) N)

def rsTail (s : ℂ) (N : ℕ) : ℂ :=
  -contourIntegral s ((N : ℝ) + 1 / 2) -
    Complex.chi s * mirrorContourIntegral (1 - s) ((N : ℝ) + 1 / 2)

/-- Exact off-line two-sum reduction with the two shifted contour integrals. -/
theorem zeta_eq_rsMain_add_rsTail {s : ℂ} (hn : s.im ≠ 0) (N : ℕ) :
    riemannZeta s = rsMain s N + rsTail s N := by
  have ho : ∀ n : ℕ, s ≠ 2 * n + 1 := by
    intro n h
    exact hn (by simpa using congrArg Complex.im h)
  have hs := riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero ho
  have h₁ := sum_cpow_neg_eq_contourIntegral_sub_contourIntegral s N
  have h₂ := congrArg (starRingEnd ℂ)
    (sum_cpow_neg_eq_contourIntegral_sub_contourIntegral ((starRingEnd ℂ) (1 - s)) N)
  change rsSum s N = _ at h₁
  have h₂' : (starRingEnd ℂ) (rsSum ((starRingEnd ℂ) (1 - s)) N) =
      mirrorContourIntegral (1 - s) ((N : ℝ) + 1 / 2) -
      mirrorContourIntegral (1 - s) (1 / 2) := by
    simpa [rsSum, mirrorContourIntegral, map_sub] using h₂
  unfold rsMain rsTail
  linear_combination hs - h₁ - Complex.chi s * h₂'

theorem firstSample_eq_rs :
    principalThree s₀ = eulerThree s₀ * (rsMain s₀ rsN + rsTail s₀ rsN) := by
  have hn : s₀.im ≠ 0 := by rw [sample_im]; norm_num
  unfold principalThree eulerThree
  rw [zeta_eq_rsMain_add_rsTail hn rsN]

/-- A certified short-sum evaluator and a certified tail approximation at the
actual sample would suffice for the original Sage box. -/
theorem firstSampleBox_of_rs_enclosures {correction : ℂ}
    (hTail : ‖eulerThree s₀ * (rsTail s₀ rsN - correction)‖ ≤ (1 / (2 * 10^11) : ℝ))
    (hSum : ‖eulerThree s₀ * (rsMain s₀ rsN + correction) - boxCenter‖ ≤
      (1 / (2 * 10^11) : ℝ)) : firstSampleBox := by
  apply firstSampleBox_of_disk
  rw [firstSample_eq_rs, show
    eulerThree s₀ * (rsMain s₀ rsN + rsTail s₀ rsN) - boxCenter =
      eulerThree s₀ * (rsTail s₀ rsN - correction) +
        (eulerThree s₀ * (rsMain s₀ rsN + correction) - boxCenter) by ring]
  exact (norm_add_le _ _).trans (by linarith)

def emN : ℕ := 10^20

def emValue : ℂ := eulerThree s₀ * zetaApproximant s₀ 0 emN

private theorem norm_sample_le : ‖s₀‖ ≤ (4000000000000 : ℝ) := by
  have h : ‖s₀‖^2 ≤ (4000000000000 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sample_re, sample_im]
    norm_num
  nlinarith [norm_nonneg s₀]

private theorem norm_sample_add_one_le : ‖s₀ + 1‖ ≤ (4000000000000 : ℝ) := by
  have h : ‖s₀ + 1‖^2 ≤ (4000000000000 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      sample_re, sample_im]
    norm_num
  nlinarith [norm_nonneg (s₀ + 1)]

private theorem norm_eulerThree_le : ‖eulerThree s₀‖ ≤ 2 := by
  have hp : ‖(3 : ℂ)^(-s₀)‖ ≤ 1 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re, sample_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  unfold eulerThree
  have hh := norm_sub_le (1 : ℂ) ((3 : ℂ) ^ (-s₀))
  rw [norm_one] at hh
  linarith

private theorem norm_em_power_le : ‖(emN : ℂ) ^ (-s₀ - 1)‖ ≤ (1 / 10^40 : ℝ) := by
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num [emN]),
    Complex.sub_re, Complex.neg_re, sample_re]
  rw [show (1 : ℂ).re = 1 by simp]
  calc
    _ ≤ (emN : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num [emN]) (by norm_num)
    _ = _ := by norm_num [emN, ← Real.rpow_intCast]

private theorem sample_em_remainder_le : ‖zetaRemainder s₀ 0 emN‖ ≤ (1 / 10^15 : ℝ) := by
  have h := norm_zetaRemainder_le s₀ 0 emN (by norm_num [emN]) (by norm_num [sample_re])
  apply h.trans
  have hgeom := norm_em_power_le
  have h₁ := norm_sample_le
  have h₂ := norm_sample_add_one_le
  unfold zetaRemainderBound
  norm_num [bernoulli_two, ascPochhammer_one, Polynomial.eval_X, norm_mul, sample_re]
  calc
    _ ≤ (4000000000000 : ℝ) / (111 / 50) *
        (1 / 12 * 4000000000000 * (1 / 10^40)) := by
      gcongr
    _ ≤ _ := by norm_num

/-- An unconditional enclosure radius around the Euler–Maclaurin approximant.
The cost of evaluating that center at this height is separate. -/
theorem firstSample_em_error : ‖principalThree s₀ - emValue‖ ≤ (2 / 10^15 : ℝ) := by
  have hne : s₀ ≠ 1 := by
    intro h
    have hh := congrArg Complex.im h
    norm_num [sample_im] at hh
  have h := riemannZeta_eq_approximant_add_remainder s₀ 0 emN (by norm_num [emN])
    (by norm_num [sample_re]) hne
  change ‖eulerThree s₀ * riemannZeta s₀ - emValue‖ ≤ _
  rw [h, emValue, mul_add, add_sub_cancel_left, norm_mul]
  calc
    _ ≤ (2 : ℝ) * (1 / 10^15) :=
      mul_le_mul norm_eulerThree_le sample_em_remainder_le (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem firstSampleBox_of_em_value (h : ‖emValue - boxCenter‖ ≤ (9 / 10^12 : ℝ)) :
    firstSampleBox := by
  apply firstSampleBox_of_disk
  rw [show principalThree s₀ - boxCenter =
    (principalThree s₀ - emValue) + (emValue - boxCenter) by ring]
  exact (norm_add_le _ _).trans (by linarith [firstSample_em_error])

end FVLT.PhaseAwarePanels.FirstSample
