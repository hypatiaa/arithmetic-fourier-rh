import FirstSampleGridReduction
import Enclosure.BinarySplit.Tactic.Enclosures

/-! Kernel interval checks for the first nonconstant term in each off-line sum. -/

open Lean Elab Term Meta BSN

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample

open Complex FirstSampleContour

def twoPhase : ℝ := -((12000701331193 / 4) * Real.log 2)

private meta def twoPhaseNear : MetaM RNear := do
  let some (E, p, Q, proof) ← mkLog2Tier? (10^34)
    | throwError "No pinned log-two tier at the requested precision"
  let l : RNear := { proof, x := mkRealFn ``Real.log mkRealTwo, neg := false,
                     cn := p, cd := Q, rn := 1, rd := E }
  negNear (← mulNear (← mkConstNear 12000701331193 4) l)

elab "firstTwoCosNear%" : term => return (← mkCosImageNear (← twoPhaseNear) (10^18)).proof
elab "firstTwoSinNear%" : term => return (← mkSinImageNear (← twoPhaseNear) (10^18)).proof

private theorem two_cos_bounds :
    (0.92613223478992 : ℝ) ≤ -Real.cos twoPhase ∧
    -Real.cos twoPhase ≤ 0.92613223478993 := by
  have ⟨hl, hu⟩ := abs_le.mp (firstTwoCosNear%)
  norm_num [Enclosure.sfrac] at hl hu
  simp only [twoPhase, Real.cos_neg]
  constructor <;> linarith

private theorem two_sin_bounds :
    (0.37719899745760 : ℝ) ≤ Real.sin twoPhase ∧
    Real.sin twoPhase ≤ 0.37719899745761 := by
  have ⟨hl, hu⟩ := abs_le.mp (firstTwoSinNear%)
  norm_num [Enclosure.sfrac] at hl hu
  simp only [twoPhase, Real.sin_neg]
  constructor <;> linarith

private theorem two_rpow_power50 (p : ℤ) :
    ((2 : ℝ) ^ ((p : ℝ) / 50)) ^ (50 : ℕ) = (2 : ℝ) ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (p : ℝ) / 50 * ((50 : ℕ) : ℝ) = (p : ℝ) by push_cast; ring,
    Real.rpow_intCast]

private theorem two_direct_amplitude :
    (0.42928271821887 : ℝ) ≤ (2 : ℝ) ^ (-(61 / 50) : ℝ) ∧
    (2 : ℝ) ^ (-(61 / 50) : ℝ) ≤ 0.42928271821889 := by
  have h := two_rpow_power50 (-61)
  push_cast at h
  simp only [neg_div] at h
  constructor
  · by_contra! hf
    have h' := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(61 / 50) : ℝ)) hf.le 50
    rw [h] at h'
    norm_num at h'
  · by_contra! hf
    have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.42928271821889) hf.le 50
    rw [h] at h'
    norm_num at h'

private theorem two_reflected_amplitude :
    (1.16473358646845 : ℝ) ≤ (2 : ℝ) ^ (11 / 50 : ℝ) ∧
    (2 : ℝ) ^ (11 / 50 : ℝ) ≤ 1.16473358646847 := by
  have h := two_rpow_power50 11
  push_cast at h
  constructor
  · by_contra! hf
    have h' := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (11 / 50 : ℝ)) hf.le 50
    rw [h] at h'
    norm_num at h'
  · by_contra! hf
    have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.16473358646847) hf.le 50
    rw [h] at h'
    norm_num at h'

private theorem two_term_formula {s : ℂ} (ht : s.im = 12000701331193 / 4) :
    ((2 : ℂ) ^ (-s)).re = (2 : ℝ) ^ (-s.re) * Real.cos twoPhase ∧
    ((2 : ℂ) ^ (-s)).im = (2 : ℝ) ^ (-s.re) * Real.sin twoPhase := by
  have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) :=
    (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hf : (2 : ℂ) ^ (-s) = exp ((Real.log 2 : ℂ) * -s) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), hlog]
  simp only [hf, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, ht, twoPhase,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2), mul_neg, neg_mul,
    and_self]

private theorem two_term_components {s : ℂ} (ht : s.im = 12000701331193 / 4)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ (2 : ℝ)^(-s.re)) (hb : (2 : ℝ)^(-s.re) ≤ b) :
    a * 0.92613223478992 ≤ -((2 : ℂ)^(-s)).re ∧
    -((2 : ℂ)^(-s)).re ≤ b * 0.92613223478993 ∧
    a * 0.37719899745760 ≤ ((2 : ℂ)^(-s)).im ∧
    ((2 : ℂ)^(-s)).im ≤ b * 0.37719899745761 := by
  rw [(two_term_formula ht).1, (two_term_formula ht).2, ← mul_neg]
  exact ⟨mul_le_mul ha' two_cos_bounds.1 (by norm_num) (by positivity),
    mul_le_mul hb two_cos_bounds.2 (by linarith [two_cos_bounds.1]) (ha.trans (ha'.trans hb)),
    mul_le_mul ha' two_sin_bounds.1 (by norm_num) (by positivity),
    mul_le_mul hb two_sin_bounds.2 (by linarith [two_sin_bounds.1]) (ha.trans (ha'.trans hb))⟩

private theorem rsSum_two (s : ℂ) : rsSum s 2 = 1 + (2 : ℂ)^(-s) := by
  unfold rsSum
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  simp

theorem direct_first_two_terms :
    ‖rsSum s₀ 2 - (⟨0.6024274368192583, 0.1619250109380351⟩ : ℂ)‖ ≤ (1 / 10^13 : ℝ) := by
  have hh := two_term_components (b := 0.42928271821889) sample_im
    (by norm_num : (0 : ℝ) ≤ 0.42928271821887)
    (by rw [sample_re]; exact two_direct_amplitude.1)
    (by rw [sample_re]; exact two_direct_amplitude.2)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hh
  rw [rsSum_two]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  have hR : |(1 + ((2 : ℂ)^(-s₀)).re - 0.6024274368192583)| ≤ (1 / 2 / 10^13 : ℝ) := by
    rw [abs_le]
    norm_num at h₁ h₂
    constructor <;> linarith
  have hI : |(((2 : ℂ)^(-s₀)).im - 0.1619250109380351)| ≤ (1 / 2 / 10^13 : ℝ) := by
    rw [abs_le]
    norm_num at h₃ h₄
    constructor <;> linarith
  change |1 + ((2 : ℂ)^(-s₀)).re - 0.6024274368192583| +
    |0 + ((2 : ℂ)^(-s₀)).im - 0.1619250109380351| ≤ _
  rw [zero_add]
  linarith

theorem reflected_first_two_terms :
    ‖rsSum reflectedSample 2 - (⟨-0.0786973193709143, 0.4393363411211000⟩ : ℂ)‖ ≤
      (1 / 10^13 : ℝ) := by
  have hRe : -reflectedSample.re = 11 / 50 := by norm_num [reflectedSample]
  have hh := two_term_components (s := reflectedSample) (b := 1.16473358646847) rfl
    (by norm_num : (0 : ℝ) ≤ 1.16473358646845)
    (by rw [hRe]; exact two_reflected_amplitude.1)
    (by rw [hRe]; exact two_reflected_amplitude.2)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hh
  rw [rsSum_two]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  have hR : |(1 + ((2 : ℂ)^(-reflectedSample)).re + 0.0786973193709143)| ≤ (1 / 2 / 10^13 : ℝ) := by
    rw [abs_le]
    norm_num at h₁ h₂
    constructor <;> linarith
  have hI : |(((2 : ℂ)^(-reflectedSample)).im - 0.4393363411211000)| ≤ (1 / 2 / 10^13 : ℝ) := by
    rw [abs_le]
    norm_num at h₃ h₄
    constructor <;> linarith
  change |1 + ((2 : ℂ)^(-reflectedSample)).re - (-0.0786973193709143)| +
    |0 + ((2 : ℂ)^(-reflectedSample)).im - 0.4393363411211000| ≤ _
  rw [zero_add, sub_neg_eq_add]
  linarith

end FVLT.PhaseAwarePanels.FirstSample
