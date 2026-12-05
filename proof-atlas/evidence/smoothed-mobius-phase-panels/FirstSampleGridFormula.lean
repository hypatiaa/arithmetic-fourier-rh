import FirstSampleFiniteArithmetic
import FirstSampleGridExp

/-! Rational-node expressions for the actual two Riemann–Siegel quadratures. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample.Grid

open scoped Real
open Complex Enclosure FirstSampleContour FirstSampleDerivative FirstSampleDisk Zeta.RiemannSiegel

def nodeP (neg : Bool) (j : ℕ) : ℕ :=
  if neg then 88449088 - j else 88449088 + j

def nodeU (neg : Bool) (j : ℕ) : ℝ := sfrac false (nodeP neg j) 128
def nodeW (neg : Bool) (j : ℕ) : ℝ := sfrac neg j 128
def nodeLog (neg : Bool) (j : ℕ) : ℝ :=
  sfrac false 1 2 * Real.log (sfrac false ((nodeP neg j)^2 + j^2) 16384)
def nodeArg (neg : Bool) (j : ℕ) : ℝ :=
  if neg then -Real.arctan ((j : ℝ) / nodeP neg j) else Real.arctan ((j : ℝ) / nodeP neg j)

def nodeExpRe (σ : ℝ) (neg : Bool) (j : ℕ) : ℝ :=
  (sfrac false 12000701331193 4 * nodeArg neg j - σ * nodeLog neg j) -
    (sfrac false 2 1 * π) * (nodeU neg j * nodeW neg j)
def nodeExpIm (σ : ℝ) (neg : Bool) (j : ℕ) : ℝ :=
  (- (sfrac false 12000701331193 4 * nodeLog neg j) - σ * nodeArg neg j) +
    π * (nodeU neg j * nodeU neg j - nodeW neg j * nodeW neg j)

def nodeAngle (neg : Bool) (j : ℕ) : ℝ := π * nodeW neg j
def denomRe (neg : Bool) (j : ℕ) : ℝ :=
  sfrac false 2 1 * (Real.sin (nodeAngle neg j) * Real.sinh (nodeAngle neg j))
def denomIm (neg : Bool) (j : ℕ) : ℝ :=
  sfrac false 2 1 * (Real.cos (nodeAngle neg j) * Real.cosh (nodeAngle neg j))

def numeratorRe (σ : ℝ) (neg : Bool) (j : ℕ) : ℝ :=
  Real.exp (nodeExpRe σ neg j) * Real.cos (nodeExpIm σ neg j)
def numeratorIm (σ : ℝ) (neg : Bool) (j : ℕ) : ℝ :=
  Real.exp (nodeExpRe σ neg j) * Real.sin (nodeExpIm σ neg j)
def normDenomSq (neg : Bool) (j : ℕ) : ℝ :=
  denomRe neg j * denomRe neg j + denomIm neg j * denomIm neg j

def gridEval (σ : ℝ) (neg : Bool) (j : ℕ) : ℂ :=
  (⟨numeratorRe σ neg j, numeratorIm σ neg j⟩ : ℂ) / ⟨denomRe neg j, denomIm neg j⟩

theorem gridEval_re (σ : ℝ) (neg : Bool) (j : ℕ) :
    (gridEval σ neg j).re =
    (numeratorRe σ neg j * denomRe neg j + numeratorIm σ neg j * denomIm neg j) *
      (normDenomSq neg j)⁻¹ := by
  rw [gridEval, Complex.div_re, Complex.normSq_apply]
  change numeratorRe σ neg j * denomRe neg j / normDenomSq neg j +
    numeratorIm σ neg j * denomIm neg j / normDenomSq neg j = _
  simp only [div_eq_mul_inv]
  ring

theorem gridEval_im (σ : ℝ) (neg : Bool) (j : ℕ) :
    (gridEval σ neg j).im =
    (numeratorIm σ neg j * denomRe neg j - numeratorRe σ neg j * denomIm neg j) *
      (normDenomSq neg j)⁻¹ := by
  rw [gridEval, Complex.div_im, Complex.normSq_apply]
  change numeratorIm σ neg j * denomRe neg j / normDenomSq neg j -
    numeratorRe σ neg j * denomIm neg j / normDenomSq neg j = _
  simp only [div_eq_mul_inv]
  ring

private theorem nodeU_eq {j : ℕ} (hj : j ≤ 768) (neg : Bool) :
    nodeU neg j = crossing + nodeW neg j := by
  cases neg
  · simp [nodeU, nodeP, nodeW, sfrac, crossing]
    ring
  · have h : j ≤ 88449088 := hj.trans (by norm_num)
    simp [nodeU, nodeP, nodeW, sfrac, crossing, Nat.cast_sub h]
    ring

private theorem nodeU_pos {j : ℕ} (hj : j ≤ 768) (neg : Bool) : 0 < nodeU neg j := by
  rw [nodeU_eq hj]
  have h : (j : ℝ) ≤ 768 := by exact_mod_cast hj
  cases neg <;> norm_num [crossing, nodeW, sfrac] <;> linarith

private theorem nodeLog_eq (neg : Bool) (j : ℕ) :
    (Complex.log (⟨nodeU neg j, nodeW neg j⟩ : ℂ)).re = nodeLog neg j := by
  rw [Complex.log_re, nodeLog]
  have hn : ‖(⟨nodeU neg j, nodeW neg j⟩ : ℂ)‖ ^ 2 =
      sfrac false (nodeP neg j ^ 2 + j ^ 2) 16384 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    cases neg <;> norm_num [nodeU, nodeW, sfrac] <;> ring
  rw [← hn, Real.log_pow, sfrac_false_div]
  ring

private theorem nodeArg_eq {j : ℕ} (hj : j ≤ 768) (neg : Bool) :
    (Complex.log (⟨nodeU neg j, nodeW neg j⟩ : ℂ)).im = nodeArg neg j := by
  rw [Complex.log_im, Complex.arg_eq_arctan_of_re_pos (nodeU_pos hj neg)]
  change Real.arctan (nodeW neg j / nodeU neg j) = _
  have hP : (nodeP neg j : ℝ) ≠ 0 := by
    have hp := nodeU_pos hj neg
    simp only [nodeU, sfrac_false_div] at hp
    intro he
    rw [he, zero_div] at hp
    exact (lt_irrefl 0) hp
  cases neg
  · have h : nodeW false j / nodeU false j = (j : ℝ) / nodeP false j := by
      simp only [nodeU, nodeW, sfrac_false_div]
      field_simp
    rw [h]
    rfl
  · have h : nodeW true j / nodeU true j = -((j : ℝ) / nodeP true j) := by
      simp [nodeU, nodeW, sfrac]
      field_simp
    rw [h, Real.arctan_neg]
    rfl

private theorem node_sin_line (w : ℝ) :
    Complex.sin ((π : ℂ) * line crossing w) = Complex.cos ((π : ℂ) * (1 + I) * (w : ℂ)) := by
  rw [show (π : ℂ) * line crossing w =
    ((π : ℂ) * (1 + I) * (w : ℂ) + π / 2) + (691008 : ℕ) * π by
      unfold line crossing
      push_cast
      ring,
    Complex.sin_antiperiodic.add_nat_mul_eq, Complex.sin_add_pi_div_two]
  norm_num

theorem gridEval_eq_contour {s : ℂ} (ht : s.im = sampleHeight)
    {j : ℕ} (hj : j ≤ 768) (neg : Bool) :
    gridEval s.re neg j = contourIntegrand s crossing (nodeW neg j) := by
  let w := nodeW neg j
  let u := nodeU neg j
  have hLine : diskLine (w : ℂ) = ⟨u, w⟩ := by
    rw [diskLine_ofReal]
    apply Complex.ext
    · rw [line_re]
      exact (nodeU_eq hj neg).symm
    · rw [line_im]
  have hExpre : (principalExponent s (w : ℂ)).re = nodeExpRe s.re neg j := by
    rw [principalExponent, hLine]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      pow_two, zero_mul, mul_zero, zero_sub, sub_zero, mul_one, add_zero]
    rw [nodeLog_eq, nodeArg_eq hj, ht]
    unfold nodeExpRe w u
    norm_num [sfrac_false_div, sampleHeight]
    ring
  have hExpim : (principalExponent s (w : ℂ)).im = nodeExpIm s.re neg j := by
    rw [principalExponent, hLine]
    simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      pow_two, zero_mul, mul_zero, sub_zero, mul_one, zero_add, add_zero]
    rw [nodeLog_eq, nodeArg_eq hj, ht]
    unfold nodeExpIm w u
    norm_num [sfrac_false_div, sampleHeight]
    ring
  have hden : (2 : ℂ) * I * Complex.sin ((π : ℂ) * diskLine (w : ℂ)) =
      ⟨denomRe neg j, denomIm neg j⟩ := by
    rw [diskLine_ofReal, node_sin_line]
    have harg : (π : ℂ) * (1 + I) * (w : ℂ) = ⟨nodeAngle neg j, nodeAngle neg j⟩ := by
      apply Complex.ext <;>
      simp [nodeAngle, w, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    rw [harg, Complex.cos_eq]
    apply Complex.ext <;>
      simp [denomRe, denomIm, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        sfrac_false_div, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sinh_ofReal_re,
        Complex.cosh_ofReal_re]
  change gridEval s.re neg j = contourIntegrand s crossing w
  rw [contourIntegrand, ← diskLine_ofReal, integrand_eq_principal s (by rw [hLine]; exact nodeU_pos hj neg),
    principalIntegrand, hden, gridEval]
  congr 1
  apply Complex.ext
  · simp [Complex.exp_re, hExpre, hExpim, numeratorRe]
  · simp [Complex.exp_im, hExpre, hExpim, numeratorIm]

def rowSign (i : ℕ) : Bool := decide (i < 768)
def rowIndex (i : ℕ) : ℕ := if i < 768 then 768 - i else i - 768
def gridRow (σ : ℝ) (i : ℕ) : ℂ := gridEval σ (rowSign i) (rowIndex i)

theorem gridRow_eq_scaledContour {s : ℂ} (ht : s.im = sampleHeight)
    {i : ℕ} (hi : i < 1537) : gridRow s.re i = scaledContour s ((-768 : ℝ) + i) := by
  unfold gridRow
  rw [gridEval_eq_contour ht (show rowIndex i ≤ 768 by unfold rowIndex; split <;> omega)]
  unfold scaledContour
  congr 1
  by_cases h : i < 768
  · rw [show rowSign i = true by simp [rowSign, h], show rowIndex i = 768-i by simp [rowIndex, h]]
    simp only [nodeW, sfrac, ite_true, neg_one_mul, Nat.cast_sub h.le, Nat.cast_ofNat]
    ring
  · have hi' : 768 ≤ i := Nat.le_of_not_gt h
    rw [show rowSign i = false by simp [rowSign, h], show rowIndex i = i-768 by simp [rowIndex, h]]
    simp only [nodeW, sfrac_false_div, Nat.cast_sub hi', Nat.cast_ofNat]
    ring

end FVLT.PhaseAwarePanels.FirstSample.Grid
