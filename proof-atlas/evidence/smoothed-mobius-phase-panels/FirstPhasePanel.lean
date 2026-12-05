import SmoothedMobiusPhasePanels
import Mathlib.Tactic.FinCases

/-! First half-unit Sage panel, in the order of the contour-slab replay.
The integer table gives ten-decimal outward bounds on weighted coefficients.
The source of the enclosures is an explicit hypothesis. -/

open scoped BigOperators

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel

def height : ℝ := 3000175332800

def center : ℂ := ⟨19 / 20, height - 7 / 4⟩

def scaled (s : ℂ) : ℂ := ((100 / 27 : ℝ) : ℂ) * (s - center)

def inPanel (s : ℂ) : Prop :=
  9 / 10 ≤ s.re ∧ s.re ≤ 1 ∧ height - 2 ≤ s.im ∧ s.im ≤ height - 3 / 2

def q : ℝ := 3 / 8

def samplePoint (j : Fin 36) : ℂ :=
  center + (27 / 100 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j.val / 36)

theorem samplePoint_zero : samplePoint 0 = ⟨61 / 50, height - 7 / 4⟩ := by
  apply Complex.ext <;> norm_num [samplePoint, center, Complex.add_re, Complex.add_im]

def firstSampleBox : Prop :=
  (7370502168 : ℝ) / 10000000000 ≤ (principalThree (samplePoint 0)).re ∧
  (principalThree (samplePoint 0)).re ≤ (7370502169 : ℝ) / 10000000000 ∧
  (541364782 : ℝ) / 10000000000 ≤ (principalThree (samplePoint 0)).im ∧
  (principalThree (samplePoint 0)).im ≤ (541364783 : ℝ) / 10000000000

private def rows : Array (ℕ × ℕ × ℕ) := #[
  (19548798, 342150942, 342708948),
  (148256848, 382724382, 410436409),
  (69965182, 281199909, 289773214),
  (17294499, 161759825, 162681716),
  (12924746, 76770646, 77851019),
  (22434421, 30527012, 37884057),
  (19854483, 9575411, 22042890),
  (13608617, 1486903, 13689607),
  (8029129, 1015765, 8093127),
  (4279484, 1392892, 4500460),
  (2119494, 1107272, 2391298),
  (993377, 721179, 1227558),
  (445742, 415209, 609168),
  (192725, 217488, 290593),
  (80490, 105165, 132433),
  (32466, 47366, 57425),
  (12628, 19998, 23652),
  (4728, 7954, 9254),
  (1702, 2992, 3443),
  (588, 1068, 1220),
  (196, 363, 413),
  (63, 118, 134),
  (19, 37, 42),
  (6, 11, 13),
  (2, 4, 5),
  (1, 1, 2),
  (1, 1, 2),
  (1, 1, 2),
  (1, 1, 2),
  (1, 1, 2),
  (1, 1, 2),
  (1, 1, 2),
  (1, 1, 2),
  (1, 1, 2),
  (1, 1, 2)
]

def row (j : Fin 35) : ℕ × ℕ × ℕ := rows[j.val]'(by simp [rows])

private theorem row_square (j : Fin 35) :
    (row j).1 ^ 2 + (row j).2.1 ^ 2 ≤ (row j).2.2 ^ 2 := by
  fin_cases j <;> norm_num [row, rows]

private theorem cap_sum : (∑ j : Fin 35, (row j).2.2) = 1374408118 := by
  decide

def folded (a : ℕ → ℂ) (k : ℕ) : ℂ := a k + aliasTail a 36 k

def weighted (a : ℕ → ℂ) (j : Fin 35) : ℂ :=
  (((19 / 20 : ℝ) ^ (j.val + 1)) : ℂ) * folded a (j.val + 1)

def coefficientBoxes (a : ℕ → ℂ) : Prop :=
  (7243844710 : ℝ) / 10000000000 ≤ (folded a 0).re ∧
  (407154010 : ℝ) / 10000000000 ≤ (folded a 0).im ∧
  ∀ j : Fin 35,
    |(weighted a j).re| ≤ (row j).1 / (10000000000 : ℝ) ∧
    |(weighted a j).im| ≤ (row j).2.1 / (10000000000 : ℝ)

theorem scaled_norm_le {s : ℂ} (hs : inPanel s) : ‖scaled s‖ ≤ (19 / 20 : ℝ) := by
  rcases hs with ⟨h1,h2,h3,h4⟩
  have hr : -(1 / 20 : ℝ) ≤ (s - center).re ∧ (s - center).re ≤ 1 / 20 := by
    simp [center]
    constructor <;> linarith
  have hi : -(1 / 4 : ℝ) ≤ (s - center).im ∧ (s - center).im ≤ 1 / 4 := by
    simp [center]
    constructor <;> linarith
  have hr2 : (s - center).re ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (by linarith [hr.1] :
      0 ≤ (1 / 20 : ℝ) + (s - center).re)]
  have hi2 : (s - center).im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (by linarith [hi.1] :
      0 ≤ (1 / 4 : ℝ) + (s - center).im)]
  have hs2 : ‖s - center‖ ^ 2 ≤ (513 / 2000 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hn : ‖s - center‖ ≤ (513 / 2000 : ℝ) := by
    nlinarith [norm_nonneg (s - center)]
  rw [scaled, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith

theorem weighted_cap {a : ℕ → ℂ} (h : coefficientBoxes a) (j : Fin 35) :
    ‖weighted a j‖ ≤ (row j).2.2 / (10000000000 : ℝ) := by
  obtain ⟨hr,hi⟩ := h.2.2 j
  have hnre : (weighted a j).re ^ 2 ≤ ((row j).1 / (10000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hnim : (weighted a j).im ^ 2 ≤ ((row j).2.1 / (10000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hc := row_square j
  have hc' : ((row j).1 : ℝ) ^ 2 + ((row j).2.1 : ℝ) ^ 2 ≤ ((row j).2.2 : ℝ) ^ 2 := by
    exact_mod_cast hc
  have hnorm : ‖weighted a j‖ ^ 2 ≤ ((row j).2.2 / (10000000000 : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg (weighted a j), (by positivity : 0 ≤ (row j).2.2 / (10000000000 : ℝ))]

theorem constant_lower {a : ℕ → ℂ} (h : coefficientBoxes a) :
    (7255 / 10000 : ℝ) ≤ ‖folded a 0‖ := by
  have hsq : (7255 / 10000 : ℝ) ^ 2 ≤ ‖folded a 0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [h.1, h.2.1,
      mul_nonneg (sub_nonneg.mpr h.1) (by linarith [h.1] :
        0 ≤ (folded a 0).re + (7243844710 : ℝ) / 10000000000),
      mul_nonneg (sub_nonneg.mpr h.2.1) (by linarith [h.2.1] :
        0 ≤ (folded a 0).im + (407154010 : ℝ) / 10000000000)]
  nlinarith [norm_nonneg (folded a 0)]

theorem nonconstant_sum_le {a : ℕ → ℂ} {u : ℂ}
    (h : coefficientBoxes a) (hu : ‖u‖ ≤ 19 / 20) :
    ‖∑ j : Fin 35, folded a (j.val + 1) * u ^ (j.val + 1)‖ ≤ (137441 / 1000000 : ℝ) := by
  calc
    _ ≤ ∑ j : Fin 35, ‖folded a (j.val + 1) * u ^ (j.val + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 35, (row j).2.2 / (10000000000 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_pow]
      calc
        _ ≤ ‖folded a (j.val + 1)‖ * (19 / 20 : ℝ) ^ (j.val + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _) (norm_nonneg _)
        _ = ‖weighted a j‖ := by
          rw [weighted, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by norm_num : 0 ≤ (19 / 20 : ℝ))]
          ring
        _ ≤ _ := weighted_cap h j
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Nat.cast_sum, cap_sum]
      norm_num

theorem firstPanel_lower_of_replayed_inputs {a : ℕ → ℂ} {s : ℂ} (hs : inPanel s)
    (hSeries : principalThree s = ∑' k : ℕ, a k * scaled s ^ k)
    (hCauchy : ∀ n, ‖a n‖ ≤ (50000000000 : ℝ) * q ^ n)
    (hCoeffs : coefficientBoxes a) :
    (5879 / 10000 : ℝ) ≤ ‖principalThree s‖ := by
  have hu := scaled_norm_le hs
  have he := norm_series_sub_folded_le (m := 36) (u := scaled s)
    (M := 50000000000) (q := q) (by positivity) (by norm_num [q]) (by norm_num [q])
    (by decide) (by linarith) hCauchy
  rw [← hSeries, Finset.sum_range_succ'] at he
  simp only [← Fin.sum_univ_eq_sum_range, pow_zero, mul_one] at he
  have htail := nonconstant_sum_le hCoeffs hu
  have hbound : ‖principalThree s - folded a 0‖ ≤ (137441 / 1000000 : ℝ) + 1 / 10000 := by
    rw [show principalThree s - folded a 0 =
       (principalThree s - ((∑ j : Fin 35, folded a (j.val + 1) * scaled s ^ (j.val + 1))
         + folded a 0)) + (∑ j : Fin 35, folded a (j.val + 1) * scaled s ^ (j.val + 1)) by ring]
    apply (norm_add_le _ _).trans
    have herror : (50000000000 : ℝ) * q ^ 36 / (1 - q) * (1 + (1 - q ^ 36)⁻¹) ≤ 1 / 10000 := by
      norm_num [q]
    exact add_le_add (he.trans herror) htail |>.trans_eq (add_comm _ _)
  have htriangle := norm_sub_norm_le (folded a 0) (principalThree s)
  rw [norm_sub_rev] at htriangle
  linarith [constant_lower hCoeffs]

theorem firstPanel_reciprocal_of_replayed_inputs {a : ℕ → ℂ} {s : ℂ} (hs : inPanel s)
    (hSeries : principalThree s = ∑' k : ℕ, a k * scaled s ^ k)
    (hCauchy : ∀ n, ‖a n‖ ≤ (50000000000 : ℝ) * q ^ n)
    (hCoeffs : coefficientBoxes a) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (10000 / 5879 : ℝ) := by
  have hb := firstPanel_lower_of_replayed_inputs hs hSeries hCauchy hCoeffs
  have hp : 0 < ‖principalThree s‖ := (by norm_num : 0 < (5879 / 10000 : ℝ)).trans_le hb
  refine ⟨(mul_ne_zero_iff.mp (norm_pos_iff.mp hp)).2, ?_⟩
  rw [norm_inv, show (10000 / 5879 : ℝ) = (5879 / 10000 : ℝ)⁻¹ by norm_num]
  exact (inv_le_inv₀ hp (by norm_num)).mpr hb

end FVLT.PhaseAwarePanels.FirstPanel
