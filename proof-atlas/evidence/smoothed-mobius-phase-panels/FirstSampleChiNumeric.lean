import FirstSampleChiStirling
import Enclosure.BinarySplit.Tactic.Enclosures

/-! Numerical rectangle for the first functional-equation factor, with kernel-checked arithmetic. -/

open Lean Elab Term Meta BSN

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample

open scoped Real
open Complex Complex.Stirling

private theorem sample_literal :
    s₀ = ⟨122 / 100, 300017533279825 / 100⟩ := by
  apply Complex.ext
  · norm_num [sample_re]
  · norm_num [sample_im]

private theorem stirling_one_explicit :
    logGammaStirling 1 s₀ =
      (s₀ - 1 / 2) * Complex.log s₀ - s₀ + (1 / 2 : ℂ) * (Real.log (2 * π) : ℂ) +
      (12 * s₀)⁻¹ := by
  rw [logGammaStirling, Finset.Icc_self, Finset.sum_singleton]
  norm_num [bernoulli_two, zpow_neg_one]
  ring

private theorem chiExponent_re_formula :
    chiExponent.re =
    (18 / 25 : ℝ) * (Real.log (2 * π) -
      (Complex.log ⟨(122 : ℝ) / 100, 300017533279825 / 100⟩).re) + 122 / 100 +
      (300017533279825 / 100 : ℝ) *
        ((Complex.log ⟨(122 : ℝ) / 100, 300017533279825 / 100⟩).im - π / 2) -
      12200 / 1080126243303730817061024546108 := by
  rw [chiExponent, stirling_one_explicit, sample_literal]
  norm_num [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.normSq_apply]
  ring

private theorem chiExponent_im_formula :
    chiExponent.im =
    (300017533279825 / 100 : ℝ) *
      (Real.log (2 * π) - (Complex.log ⟨(122 : ℝ) / 100, 300017533279825 / 100⟩).re + 1) +
      (122 / 100 : ℝ) * (π / 2) -
      (18 / 25 : ℝ) * (Complex.log ⟨(122 : ℝ) / 100, 300017533279825 / 100⟩).im +
      30001753327982500 / 1080126243303730817061024546108 := by
  rw [chiExponent, stirling_one_explicit, sample_literal]
  norm_num [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im, Complex.inv_im, Complex.normSq_apply]
  ring

private meta def chiExponentNear : MetaM CNear := do
  let D := 10^34
  let p ← mkPiNear D
  let p2 ← mulNear (← mkConstNear 1 2) p
  let q ← mkLogImageNear (← mulNear (← mkConstNear 2 1) p) D
  let l ← cLogNear 122 300017533279825 100 D
  let g ← subNear q l.re
  let t ← mkConstNear 300017533279825 100
  let σ ← mkConstNear 122 100
  let σm ← mkConstNear 18 25
  let r ← addNear (← mulNear σm g) σ
  let r ← addNear r (← mulNear t (← subNear l.im p2))
  let r ← subNear r (← mkConstNear 12200 1080126243303730817061024546108)
  let i ← mulNear t (← addNear g (← mkConstNear 1 1))
  let i ← addNear i (← mulNear σ p2)
  let i ← subNear i (← mulNear σm l.im)
  let i ← addNear i (← mkConstNear 30001753327982500 1080126243303730817061024546108)
  return { re := r, im := i }

elab "firstChiRealNear%" : term => return (← chiExponentNear).re.proof
elab "firstChiCosNear%" : term =>
  return (← mkCosImageNear (← chiExponentNear).im (10^18)).proof
elab "firstChiSinNear%" : term =>
  return (← mkSinImageNear (← chiExponentNear).im (10^18)).proof

elab "firstChiExpLoNear%" : term =>
  return (← mkExpCert 1936210664213684 (10^14) (10^26) 2).1

elab "firstChiExpHiNear%" : term =>
  return (← mkExpCert 1936210664213681 (10^14) (10^26) 2).1

private theorem chi_real_exp_bounds :
    (0.00000000390071236758050 : ℝ) ≤ Real.exp chiExponent.re ∧
    Real.exp chiExponent.re ≤ 0.00000000390071236758064 := by
  have ⟨hl, hu⟩ := abs_le.mp (firstChiRealNear%)
  norm_num [Enclosure.sfrac] at hl hu
  have hre₁ : (-19.36210664213684 : ℝ) ≤ chiExponent.re := by rw [chiExponent_re_formula]; linarith
  have hre₂ : chiExponent.re ≤ (-19.36210664213681 : ℝ) := by rw [chiExponent_re_formula]; linarith
  have ⟨hl', _⟩ := abs_le.mp (firstChiExpLoNear%)
  have ⟨_, hu'⟩ := abs_le.mp (firstChiExpHiNear%)
  norm_num [Enclosure.sfrac] at hl' hu'
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.2 hre₁)
    norm_num
    linarith
  · refine (Real.exp_le_exp.2 hre₂).trans ?_
    norm_num
    linarith

private theorem chi_cos_bounds :
    (0.77295591331040 : ℝ) ≤ -Real.cos chiExponent.im ∧
    -Real.cos chiExponent.im ≤ 0.77295591331060 := by
  have ⟨hl, hu⟩ := abs_le.mp (firstChiCosNear%)
  norm_num [Enclosure.sfrac] at hl hu
  rw [chiExponent_im_formula, show π / 2 = (1 / 2 : ℝ) * π by ring]
  norm_num
  constructor <;> linarith

private theorem chi_sin_bounds :
    (0.63445973558470 : ℝ) ≤ Real.sin chiExponent.im ∧
    Real.sin chiExponent.im ≤ 0.63445973558490 := by
  have ⟨hl, hu⟩ := abs_le.mp (firstChiSinNear%)
  norm_num [Enclosure.sfrac] at hl hu
  rw [chiExponent_im_formula, show π / 2 = (1 / 2 : ℝ) * π by ring]
  norm_num
  constructor <;> linarith

def chiCenter : ℂ := ⟨-3015078690644852 / 10^24, 2474844937327424 / 10^24⟩

private theorem chi_model_disk : ‖exp chiExponent - chiCenter‖ ≤ (2 / 10^21 : ℝ) := by
  have ⟨ha₁, ha₂⟩ := chi_real_exp_bounds
  have ⟨hc₁, hc₂⟩ := chi_cos_bounds
  have ⟨hs₁, hs₂⟩ := chi_sin_bounds
  have hR₁ := mul_le_mul ha₁ hc₁ (by norm_num) (Real.exp_nonneg _)
  have hR₂ := mul_le_mul ha₂ hc₂ (by linarith) (by norm_num)
  have hI₁ := mul_le_mul ha₁ hs₁ (by norm_num) (Real.exp_nonneg _)
  have hI₂ := mul_le_mul ha₂ hs₂ (by linarith) (by norm_num)
  have hre : |(exp chiExponent - chiCenter).re| ≤ (1 / 10^21 : ℝ) := by
    rw [Complex.sub_re, Complex.exp_re, chiCenter, abs_le]
    norm_num at *
    constructor <;> linarith
  have him : |(exp chiExponent - chiCenter).im| ≤ (1 / 10^21 : ℝ) := by
    rw [Complex.sub_im, Complex.exp_im, chiCenter, abs_le]
    norm_num at *
    constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem first_sample_chi_complex_disk :
    ‖chi s₀ - chiCenter‖ ≤ (3 / 10^21 : ℝ) := by
  have hnorm : ‖exp chiExponent‖ ≤ 1 := by rw [Complex.norm_exp]; linarith [chi_real_exp_bounds.2]
  have h := chi_stirling_model_error hnorm
  rw [show chi s₀ - chiCenter = (chi s₀ - exp chiExponent) + (exp chiExponent - chiCenter) by ring]
  exact (norm_add_le _ _).trans (by linarith [chi_model_disk])

end FVLT.PhaseAwarePanels.FirstSample
