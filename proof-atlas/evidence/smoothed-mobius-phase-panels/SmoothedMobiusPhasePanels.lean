import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Geometric sampling errors and signed phase exclusion for the finite
principal-mod-3 contour panels. The evaluation enclosures are explicit inputs. -/

open scoped BigOperators Topology
open Filter Set

noncomputable section
namespace FVLT.PhaseAwarePanels

/-- Projection on the direction of the anchor, without normalizing its length. -/
def phase (a z : ℂ) : ℝ := ((starRingEnd ℂ a) * z).re

theorem norm_lower_of_phase {a p z : ℂ} {error floor : ℝ}
    (ha : a ≠ 0) (herror : ‖z - p‖ ≤ error)
    (hphase : ‖a‖ * floor + ‖a‖ * error ≤ phase a p) :
    floor ≤ ‖z‖ := by
  have hp : phase a p - phase a z ≤ ‖a‖ * ‖p - z‖ := by
    calc
      phase a p - phase a z = ((starRingEnd ℂ a) * (p - z)).re := by
        simp only [phase, mul_sub, Complex.sub_re]
      _ ≤ ‖(starRingEnd ℂ a) * (p - z)‖ := Complex.re_le_norm _
      _ = _ := by rw [norm_mul, Complex.norm_conj]
  have hz : phase a z ≤ ‖a‖ * ‖z‖ := by
    simpa only [phase, norm_mul, Complex.norm_conj]
      using Complex.re_le_norm ((starRingEnd ℂ a) * z)
  have herror' : ‖p - z‖ ≤ error := by
    rw [norm_sub_rev]
    exact herror
  have hb := mul_le_mul_of_nonneg_left herror' (norm_nonneg a)
  apply le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr ha)
  linarith

theorem reciprocal_of_phase {a p z : ℂ} {error floor : ℝ}
    (ha : a ≠ 0) (hf : 0 < floor) (herror : ‖z - p‖ ≤ error)
    (hphase : ‖a‖ * floor + ‖a‖ * error ≤ phase a p) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ floor⁻¹ := by
  have h := norm_lower_of_phase ha herror hphase
  have hz : 0 < ‖z‖ := hf.trans_le h
  exact ⟨norm_pos_iff.mp hz, by
    rw [norm_inv]
    exact (inv_le_inv₀ hz hf).mpr h⟩

/-- Root-of-unity sampling retains just the constant mode on this one orbit. -/
theorem circle_average_filter {w : ℂ} {m : ℕ} (hm : 0 < m)
    (hw : w ^ m = 1) :
    (m : ℂ)⁻¹ * (∑ j ∈ Finset.range m, w ^ j) = if w = 1 then 1 else 0 := by
  by_cases h : w = 1
  · have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp [h, hmC]
  · have hz : (∑ j ∈ Finset.range m, w ^ j) * (w - 1) = 0 := by
      rw [geom_sum_mul, hw, sub_self]
    have hs := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h)
    simp [h, hs]

theorem norm_tsum_le_geometric {a : ℕ → ℂ} {M q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (ha : ∀ n, ‖a n‖ ≤ M * q ^ n) :
    ‖∑' n, a n‖ ≤ M / (1 - q) := by
  have hg := (hasSum_geometric_of_lt_one hq hq1).mul_left M
  have hs : Summable a := hg.summable.of_norm_bounded ha
  calc
    ‖∑' n, a n‖ ≤ ∑' n, ‖a n‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n, M * q ^ n := hs.norm.tsum_le_tsum ha hg.summable
    _ = _ := by rw [hg.tsum_eq, div_eq_mul_inv]

def taylorTail (a : ℕ → ℂ) (m : ℕ) (u : ℂ) : ℂ :=
  ∑' j : ℕ, a (m + j) * u ^ (m + j)

def aliasTail (a : ℕ → ℂ) (m k : ℕ) : ℂ :=
  ∑' j : ℕ, a (k + m * (j + 1))

theorem norm_taylorTail_le {a : ℕ → ℂ} {M q : ℝ} {m : ℕ} {u : ℂ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hu : ‖u‖ ≤ 1)
    (ha : ∀ n, ‖a n‖ ≤ M * q ^ n) :
    ‖taylorTail a m u‖ ≤ M * q ^ m / (1 - q) := by
  apply norm_tsum_le_geometric hq hq1
  intro j
  rw [norm_mul, norm_pow]
  calc
    ‖a (m + j)‖ * ‖u‖ ^ (m + j) ≤ ‖a (m + j)‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg u) hu) (norm_nonneg _)
    _ ≤ (M * q ^ m) * q ^ j := by simpa [pow_add, mul_assoc] using ha (m + j)

theorem norm_aliasTail_le {a : ℕ → ℂ} {M q : ℝ} {m : ℕ} (k : ℕ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hm : 0 < m)
    (ha : ∀ n, ‖a n‖ ≤ M * q ^ n) :
    ‖aliasTail a m k‖ ≤ M * q ^ (k + m) / (1 - q ^ m) := by
  apply norm_tsum_le_geometric (pow_nonneg hq m) (pow_lt_one₀ hq hq1 hm.ne')
  intro j
  have h := ha (k + m * (j + 1))
  rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm k (m * j) m,
    pow_add, pow_mul, ← mul_assoc] at h
  simpa only [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm k (m * j) m] using h

/-- The tail plus the contributions aliased into the retained Fourier modes. -/
theorem norm_sample_remainder_le {a : ℕ → ℂ} {M q : ℝ} {m : ℕ} {u : ℂ}
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hq1 : q < 1) (hm : 0 < m) (hu : ‖u‖ ≤ 1)
    (ha : ∀ n, ‖a n‖ ≤ M * q ^ n) :
    ‖taylorTail a m u - (∑ k ∈ Finset.range m, aliasTail a m k * u ^ k)‖ ≤
      M * q ^ m / (1 - q) * (1 + (1 - q ^ m)⁻¹) := by
  have hqM : q ^ m < 1 := pow_lt_one₀ hq hq1 hm.ne'
  have hconst : 0 ≤ M * q ^ m / (1 - q ^ m) :=
    div_nonneg (mul_nonneg hM (pow_nonneg hq _)) (sub_nonneg.mpr hqM.le)
  have hfinite : (∑ k ∈ Finset.range m, q ^ k) ≤ (1 - q)⁻¹ := by
    exact (hasSum_geometric_of_lt_one hq hq1).summable.sum_le_tsum
      (Finset.range m) (fun n _ => pow_nonneg hq n) |>.trans_eq
        (hasSum_geometric_of_lt_one hq hq1).tsum_eq
  have hf : ‖∑ k ∈ Finset.range m, aliasTail a m k * u ^ k‖ ≤
      (M * q ^ m / (1 - q ^ m)) * (1 - q)⁻¹ := by
    calc
      _ ≤ ∑ k ∈ Finset.range m, ‖aliasTail a m k * u ^ k‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range m, (M * q ^ m / (1 - q ^ m)) * q ^ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, norm_pow]
        calc
          _ ≤ ‖aliasTail a m k‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg u) hu) (norm_nonneg _)
          _ ≤ (M * q ^ m / (1 - q ^ m)) * q ^ k := by
            have h := norm_aliasTail_le k hq hq1 hm ha
            rw [mul_one]
            convert h using 1
            rw [pow_add]
            ring
      _ = (M * q ^ m / (1 - q ^ m)) * (∑ k ∈ Finset.range m, q ^ k) := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hfinite hconst
  calc
    _ ≤ ‖taylorTail a m u‖ + ‖∑ k ∈ Finset.range m, aliasTail a m k * u ^ k‖ :=
      norm_sub_le _ _
    _ ≤ M * q ^ m / (1 - q) + (M * q ^ m / (1 - q ^ m)) * (1 - q)⁻¹ :=
      add_le_add (norm_taylorTail_le hq hq1 hu ha) hf
    _ = _ := by ring

/-- A Taylor series evaluated against the polynomial with the aliased
coefficients recovered by circular sampling. -/
theorem norm_series_sub_folded_le {a : ℕ → ℂ} {M q : ℝ} {m : ℕ} {u : ℂ}
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hq1 : q < 1) (hm : 0 < m) (hu : ‖u‖ ≤ 1)
    (ha : ∀ n, ‖a n‖ ≤ M * q ^ n) :
    ‖(∑' j : ℕ, a j * u ^ j) -
      (∑ k ∈ Finset.range m, (a k + aliasTail a m k) * u ^ k)‖ ≤
      M * q ^ m / (1 - q) * (1 + (1 - q ^ m)⁻¹) := by
  have hg := (hasSum_geometric_of_lt_one hq hq1).mul_left M
  have hs : Summable (fun j : ℕ => a j * u ^ j) := hg.summable.of_norm_bounded (by
    intro j
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖a j‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg u) hu) (norm_nonneg _)
      _ ≤ _ := by simpa using ha j)
  have hsplit : (∑ k ∈ Finset.range m, a k * u ^ k) + taylorTail a m u =
      ∑' j : ℕ, a j * u ^ j := by
    simpa only [taylorTail, Nat.add_comm m] using hs.sum_add_tsum_nat_add m
  rw [← hsplit]
  simp only [add_mul, Finset.sum_add_distrib, add_sub_add_left_eq_sub]
  exact norm_sample_remainder_le hM hq hq1 hm hu ha

/-- The actual denominator in the principal-modulo-three Mellin kernel. -/
def principalThree (s : ℂ) : ℂ := (1 - (3 : ℂ) ^ (-s)) * riemannZeta s

theorem principalThree_reciprocal_of_phase {s a p : ℂ} {error floor : ℝ}
    (ha : a ≠ 0) (hf : 0 < floor) (herror : ‖principalThree s - p‖ ≤ error)
    (hphase : ‖a‖ * floor + ‖a‖ * error ≤ phase a p) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ floor⁻¹ := by
  obtain ⟨h, hb⟩ := reciprocal_of_phase ha hf herror hphase
  exact ⟨(mul_ne_zero_iff.mp h).2, hb⟩

/-- Uniform statement for a panel furnished with a Taylor representation
and a signed lower projection of its folded polynomial. -/
theorem principalThree_reciprocal_of_folded_series
    {s anchor u : ℂ} {a : ℕ → ℂ} {M q floor : ℝ} {m : ℕ}
    (haa : anchor ≠ 0) (hf : 0 < floor)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hq1 : q < 1) (hm : 0 < m) (hu : ‖u‖ ≤ 1)
    (ha : ∀ n, ‖a n‖ ≤ M * q ^ n)
    (hseries : principalThree s = ∑' j : ℕ, a j * u ^ j)
    (hphase : ‖anchor‖ * floor + ‖anchor‖ *
        (M * q ^ m / (1 - q) * (1 + (1 - q ^ m)⁻¹)) ≤
      phase anchor (∑ k ∈ Finset.range m, (a k + aliasTail a m k) * u ^ k)) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ floor⁻¹ := by
  apply principalThree_reciprocal_of_phase haa hf _ hphase
  rw [hseries]
  exact norm_series_sub_folded_le hM hq hq1 hm hu ha

/-- The midpoint-normalized coordinate in which the two completed poles
are indexed by the integers -1 and 1. -/
def centeredCompleted (u : ℂ) : ℂ := completedRiemannZeta ((u + 1) / 2)

theorem centeredCompleted_neg (u : ℂ) : centeredCompleted (-u) = centeredCompleted u := by
  unfold centeredCompleted
  rw [show (-u + 1) / 2 = 1 - (u + 1) / 2 by ring, completedRiemannZeta_one_sub]

/-- The centered principal parts have residues +2 at +1 and -2 at -1. -/
theorem centeredCompleted_principal_parts (u : ℂ) :
    centeredCompleted u =
      completedRiemannZeta₀ ((u + 1) / 2) + 2 / (u - 1) - 2 / (u + 1) := by
  rw [centeredCompleted, completedRiemannZeta_eq, div_div_eq_mul_div,
    show 1 - (u + 1) / 2 = -(u - 1) / 2 by ring, div_div_eq_mul_div, div_neg]
  ring

theorem centeredCompleted_entire_remainder :
    Differentiable ℂ (fun u : ℂ => completedRiemannZeta₀ ((u + 1) / 2)) :=
  differentiable_completedZeta₀.comp ((differentiable_id.add_const 1).div_const 2)

private theorem tendsto_of_principal_part {F G : ℂ → ℂ} {c residue : ℂ}
    (hG : ContinuousAt G c) (hF : ∀ u, F u = G u + residue / (u - c)) :
    Tendsto (fun u => (u - c) * F u) (𝓝[≠] c) (𝓝 residue) := by
  have hC : ContinuousAt (fun u : ℂ => (u - c) * G u + residue) c :=
    (((continuous_id.sub continuous_const).continuousAt).mul hG).add continuousAt_const
  have hlim : Tendsto (fun u : ℂ => (u - c) * G u + residue) (𝓝[≠] c) (𝓝 residue) := by
    simpa using hC.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - c ≠ 0 := sub_ne_zero.mpr (by simpa using hu)
  have hcancel : (u - c) * (residue / (u - c)) = residue := by field_simp
  rw [hF, mul_add, hcancel]

theorem centeredCompleted_residue_pos :
    Tendsto (fun u => (u - 1) * centeredCompleted u) (𝓝[≠] (1 : ℂ)) (𝓝 (2 : ℂ)) := by
  apply tendsto_of_principal_part (G := fun u => completedRiemannZeta₀ ((u + 1) / 2) - 2 / (u + 1))
  · apply centeredCompleted_entire_remainder.continuous.continuousAt.sub
    exact continuousAt_const.div ((continuous_id.add continuous_const).continuousAt) (by norm_num)
  · intro u
    rw [centeredCompleted_principal_parts]
    ring

theorem centeredCompleted_residue_neg :
    Tendsto (fun u => (u - (-1)) * centeredCompleted u) (𝓝[≠] (-1 : ℂ)) (𝓝 (-2 : ℂ)) := by
  apply tendsto_of_principal_part (G := fun u => completedRiemannZeta₀ ((u + 1) / 2) + 2 / (u - 1))
  · apply centeredCompleted_entire_remainder.continuous.continuousAt.add
    exact continuousAt_const.div ((continuous_id.sub continuous_const).continuousAt) (by norm_num)
  · intro u
    rw [centeredCompleted_principal_parts, sub_neg_eq_add]
    ring

end FVLT.PhaseAwarePanels
