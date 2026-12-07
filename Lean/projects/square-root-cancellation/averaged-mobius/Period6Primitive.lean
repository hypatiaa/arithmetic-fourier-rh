import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.IntervalCases

/-! The exact period-six counting discrepancy and its bounded primitive. -/

open MeasureTheory Set

namespace MobiusBand

/-- Count the positive integers through a real cutoff that are coprime to six. -/
noncomputable def coprimeSixCount (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter fun k => k.Coprime 6).card

theorem coprimeSixCount_eq_card (y : ℝ) :
    coprimeSixCount y = ((Finset.Icc 1 ⌊y⌋₊).filter fun k => k.Coprime 6).card := rfl

/-- The representative of a real number in the half-open period [0,6). -/
noncomputable def periodSixRep (y : ℝ) : ℝ := 6 * Int.fract (y / 6)

theorem periodSixRep_nonneg (y : ℝ) : 0 ≤ periodSixRep y :=
  mul_nonneg (by norm_num) (Int.fract_nonneg _)

theorem periodSixRep_lt (y : ℝ) : periodSixRep y < 6 := by
  unfold periodSixRep
  linarith [Int.fract_lt_one (y / 6)]

theorem periodSixRep_eq (y : ℝ) : periodSixRep y = y - 6 * (⌊y / 6⌋ : ℤ) := by
  unfold periodSixRep Int.fract
  ring

theorem periodSixRep_of_interval {y : ℝ} (h₀ : 0 ≤ y) (h₆ : y < 6) :
    periodSixRep y = y := by
  have hf : ⌊y / 6⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  simp [periodSixRep_eq, hf]

theorem periodSixRep_periodic : Function.Periodic periodSixRep 6 := by
  intro y
  unfold periodSixRep
  rw [show (y + 6) / 6 = y / 6 + 1 by ring, Int.fract_add_one]

private noncomputable def periodCount (r : ℝ) : ℝ :=
  if r < 1 then 0 else if r < 5 then 1 else 2

/-- Extend the exact discrepancy for nonnegative cutoffs periodically to all reals. -/
noncomputable def rho (y : ℝ) : ℝ :=
  periodCount (periodSixRep y) - periodSixRep y / 3

theorem rho_periodic : Function.Periodic rho 6 := by
  intro y
  simp only [rho, periodSixRep_periodic y]

private theorem count_nat_succ (n : ℕ) :
    ((Finset.Icc 1 (n + 1)).filter fun k => k.Coprime 6).card =
      ((Finset.Icc 1 n).filter fun k => k.Coprime 6).card +
        if (n + 1).Coprime 6 then 1 else 0 := by
  have hi : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hi, Finset.filter_insert]
  by_cases h : (n + 1).Coprime 6
  · simp only [ite_eq_left h]
    apply Finset.card_insert_of_notMem
    intro hm
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    omega
  · simp only [ite_eq_right h, Nat.add_zero]

private theorem coprime_six_mod (n : ℕ) : n.Coprime 6 ↔ (n % 6).Coprime 6 := by
  conv_lhs => rw [← Nat.mod_add_div n 6]
  exact Nat.coprime_add_mul_left_left _ _ _

private theorem count_nat_formula (n : ℕ) :
    ((Finset.Icc 1 n).filter fun k => k.Coprime 6).card =
      2 * (n / 6) + (if 1 ≤ n % 6 then 1 else 0) + (if 5 ≤ n % 6 then 1 else 0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [count_nat_succ, ih]
    simp only [coprime_six_mod (n + 1)]
    have h : n % 6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases hr : n % 6
    all_goals
      have hmod : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
      simp only [hmod, hr]
      norm_num [Nat.Coprime]
      omega

theorem coprimeSixCount_add_periods (y : ℝ) (hy : 0 ≤ y) (k : ℕ) :
    coprimeSixCount (y + (6 * k : ℕ)) = coprimeSixCount y + 2 * k := by
  simp only [coprimeSixCount, Nat.floor_add_natCast hy, count_nat_formula]
  have hd : (⌊y⌋₊ + 6 * k) / 6 = ⌊y⌋₊ / 6 + k := by omega
  have hm : (⌊y⌋₊ + 6 * k) % 6 = ⌊y⌋₊ % 6 := by omega
  rw [hd, hm]
  omega

private theorem count_period {r : ℝ} (h₀ : 0 ≤ r) (h₆ : r < 6) :
    (coprimeSixCount r : ℝ) = periodCount r := by
  have hf₆ : ⌊r⌋₊ < 6 := (Nat.floor_lt h₀).2 (by exact_mod_cast h₆)
  have h1 : 1 ≤ ⌊r⌋₊ ↔ (1 : ℝ) ≤ r := by exact_mod_cast (Nat.le_floor_iff (n := 1) h₀)
  have h5 : 5 ≤ ⌊r⌋₊ ↔ (5 : ℝ) ≤ r := by exact_mod_cast (Nat.le_floor_iff (n := 5) h₀)
  rw [coprimeSixCount, count_nat_formula, Nat.div_eq_of_lt hf₆, Nat.mod_eq_of_lt hf₆]
  unfold periodCount
  by_cases hr₁ : r < 1
  · have hh₁ : ¬ 1 ≤ ⌊r⌋₊ := fun h => hr₁.not_ge (h1.mp h)
    have hh₅ : ¬ 5 ≤ ⌊r⌋₊ := fun h => hh₁ (by omega)
    simp [hr₁, hh₁, hh₅]
  · have hh₁ := h1.mpr (le_of_not_gt hr₁)
    by_cases hr₅ : r < 5
    · have hh₅ : ¬ 5 ≤ ⌊r⌋₊ := fun h => hr₅.not_ge (h5.mp h)
      simp [hr₁, hr₅, hh₁, hh₅]
    · have hh₅ := h5.mpr (le_of_not_gt hr₅)
      norm_num [hr₁, hr₅, hh₁, hh₅]

theorem rho_eq_count_sub {y : ℝ} (hy : 0 ≤ y) :
    rho y = (coprimeSixCount y : ℝ) - y / 3 := by
  let r := periodSixRep y
  let k := ⌊y / 6⌋₊
  have hfloor := Int.natCast_floor_eq_floor (show 0 ≤ y / 6 by positivity)
  have hsplit : y = r + (6 * k : ℕ) := by
    dsimp only [r, k]
    rw [periodSixRep_eq, ← hfloor]
    push_cast
    ring
  have hcount := congrArg (fun n : ℕ => (n : ℝ))
    (coprimeSixCount_add_periods r (periodSixRep_nonneg y) k)
  rw [← hsplit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    count_period (periodSixRep_nonneg y) (periodSixRep_lt y)] at hcount
  unfold rho
  change periodCount r - r / 3 = (coprimeSixCount y : ℝ) - y / 3
  rw [hcount]
  push_cast at hsplit
  linarith

theorem abs_rho_le (y : ℝ) : |rho y| ≤ 2 / 3 := by
  have h₀ := periodSixRep_nonneg y
  have h₆ := periodSixRep_lt y
  unfold rho periodCount
  rw [abs_le]
  split
  · constructor <;> linarith
  · rename_i h₁
    have h₁' := le_of_not_gt h₁
    split
    · constructor <;> linarith
    · rename_i h₅
      have h₅' := le_of_not_gt h₅
      constructor <;> linarith

/-- The exact polynomial pieces of the canonical primitive over one period. -/
private noncomputable def primitiveOnPeriod (r : ℝ) : ℝ :=
  if r < 1 then -(r ^ 2) / 6
  else if r < 5 then r - 1 - r ^ 2 / 6
  else 2 * r - 6 - r ^ 2 / 6

/-- The canonical period-six primitive, with value zero at each multiple of six. -/
noncomputable def primitive (y : ℝ) : ℝ := primitiveOnPeriod (periodSixRep y)

theorem primitive_periodic : Function.Periodic primitive 6 := by
  intro y
  simp only [primitive, periodSixRep_periodic y]

theorem primitive_eq_on_period {y : ℝ} (h₀ : 0 ≤ y) (h₆ : y ≤ 6) :
    primitive y =
      if y ≤ 1 then -(y ^ 2) / 6
      else if y ≤ 5 then y - 1 - y ^ 2 / 6
      else 2 * y - 6 - y ^ 2 / 6 := by
  rcases h₆.eq_or_lt with rfl | h₆
  · unfold primitive primitiveOnPeriod periodSixRep
    norm_num
  rw [primitive, periodSixRep_of_interval h₀ h₆]
  unfold primitiveOnPeriod
  rcases lt_trichotomy y 1 with h₁ | rfl | h₁
  · simp [h₁, h₁.le]
  · norm_num
  · rcases lt_trichotomy y 5 with h₅ | rfl | h₅
    · simp [h₁.not_gt, h₁.not_ge, h₅, h₅.le]
    · norm_num
    · simp [h₁.not_gt, h₁.not_ge, h₅.not_ge, h₅.not_gt]

theorem primitive_bounds (y : ℝ) : -(1 / 6) ≤ primitive y ∧ primitive y ≤ 1 / 2 := by
  have h₀ := periodSixRep_nonneg y
  have h₆ := periodSixRep_lt y
  unfold primitive primitiveOnPeriod
  split
  · rename_i h₁
    constructor <;> nlinarith [sq_nonneg (periodSixRep y),
      mul_nonneg h₀ (sub_nonneg.mpr h₁.le)]
  · rename_i h₁
    have h₁' := le_of_not_gt h₁
    split
    · rename_i h₅
      constructor <;>
        nlinarith [sq_nonneg (periodSixRep y - 3),
          mul_nonneg (sub_nonneg.mpr h₁') (sub_nonneg.mpr h₅.le)]
    · rename_i h₅
      have h₅' := le_of_not_gt h₅
      constructor <;>
        nlinarith [sq_nonneg (periodSixRep y - 6),
          mul_nonneg (sub_nonneg.mpr h₅') (sub_nonneg.mpr h₆.le)]

theorem abs_primitive_sub_le (a b : ℝ) : |primitive b - primitive a| ≤ 2 / 3 := by
  have ⟨ha₁, ha₂⟩ := primitive_bounds a
  have ⟨hb₁, hb₂⟩ := primitive_bounds b
  rw [abs_le]
  constructor <;> linarith

theorem measurable_rho : Measurable rho := by
  have hm : Measurable periodSixRep := by
    unfold periodSixRep
    exact measurable_const.mul ((measurable_id.div_const _).fract)
  unfold rho periodCount
  exact (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const)).sub
      (hm.div_const _)

theorem rho_intervalIntegrable (a b : ℝ) : IntervalIntegrable rho volume a b :=
  intervalIntegrable_const.mono_fun' (g := fun _ => (2 : ℝ) / 3)
    measurable_rho.aestronglyMeasurable <| by
      filter_upwards with y
      exact abs_rho_le y

private theorem integral_rho_affine {a b c : ℝ} (hab : a ≤ b)
    (he : Set.EqOn rho (fun y => c - y / 3) (Set.Ioo a b)) :
    (∫ y in a..b, rho y) = (b - a) * c - (b ^ 2 - a ^ 2) / 6 := by
  have hi : IntervalIntegrable (fun y : ℝ => y / 3) volume a b :=
    (continuous_id.div_const (3 : ℝ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr_Ioo_of_le hab he,
    intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
  simp only [smul_eq_mul]
  ring

private theorem integral_zero_one_piece {b : ℝ} (h₀ : 0 ≤ b) (h₁ : b ≤ 1) :
    (∫ y in 0..b, rho y) = -(b ^ 2) / 6 := by
  rw [integral_rho_affine (c := 0) h₀]
  · ring
  · intro y hy
    have hl : y < 1 := hy.2.trans_le h₁
    rw [rho, periodSixRep_of_interval hy.1.le (by linarith)]
    simp [periodCount, hl]

private theorem integral_one_five_piece {b : ℝ} (h₁ : 1 ≤ b) (h₅ : b ≤ 5) :
    (∫ y in 1..b, rho y) = b - 1 - (b ^ 2 - 1) / 6 := by
  rw [integral_rho_affine (c := 1) h₁]
  · ring
  · intro y hy
    have hl : y < 5 := hy.2.trans_le h₅
    rw [rho, periodSixRep_of_interval (by linarith [hy.1]) (by linarith)]
    simp [periodCount, hy.1.not_gt, hl]

private theorem integral_five_six_piece {b : ℝ} (h₅ : 5 ≤ b) (h₆ : b ≤ 6) :
    (∫ y in 5..b, rho y) = 2 * (b - 5) - (b ^ 2 - 25) / 6 := by
  rw [integral_rho_affine (c := 2) h₅]
  · ring
  · intro y hy
    have hl : ¬ y < 1 := by linarith [hy.1]
    rw [rho, periodSixRep_of_interval (by linarith [hy.1]) (hy.2.trans_le h₆)]
    simp [periodCount, hl, hy.1.not_gt]

private theorem integral_rho_from_zero_on_period {b : ℝ} (h₀ : 0 ≤ b) (h₆ : b ≤ 6) :
    (∫ y in 0..b, rho y) = primitive b := by
  rw [primitive_eq_on_period h₀ h₆]
  by_cases h₁ : b ≤ 1
  · rw [ite_eq_left h₁, integral_zero_one_piece h₀ h₁]
  rw [ite_eq_right h₁,
    ← intervalIntegral.integral_add_adjacent_intervals
      (rho_intervalIntegrable 0 1) (rho_intervalIntegrable 1 b),
    integral_zero_one_piece zero_le_one le_rfl]
  by_cases h₅ : b ≤ 5
  · rw [ite_eq_left h₅, integral_one_five_piece (le_of_not_ge h₁) h₅]
    ring
  rw [ite_eq_right h₅,
    ← intervalIntegral.integral_add_adjacent_intervals
      (rho_intervalIntegrable 1 5) (rho_intervalIntegrable 5 b),
    integral_one_five_piece (by norm_num) le_rfl, integral_five_six_piece (le_of_not_ge h₅) h₆]
  ring

theorem integral_rho_one_period : (∫ y in 0..6, rho y) = 0 := by
  rw [integral_rho_from_zero_on_period (by norm_num) le_rfl,
    primitive_eq_on_period (by norm_num) le_rfl]
  norm_num

private theorem integral_rho_from_zero (b : ℝ) : (∫ y in 0..b, rho y) = primitive b := by
  have hper : Function.Periodic (fun b : ℝ => ∫ y in 0..b, rho y) 6 := by
    intro x
    change (∫ y in 0..x+6, rho y) = ∫ y in 0..x, rho y
    rw [rho_periodic.intervalIntegral_add_eq_add 0 x rho_intervalIntegrable, zero_add,
      integral_rho_one_period, add_zero]
  let k := ⌊b / 6⌋
  have hr : periodSixRep b + k • (6 : ℝ) = b := by
    rw [periodSixRep_eq, zsmul_eq_mul]
    dsimp only [k]
    ring
  have hf := (hper.zsmul k) (periodSixRep b)
  have hp := (primitive_periodic.zsmul k) (periodSixRep b)
  change (∫ y in 0..periodSixRep b + k • 6, rho y) = ∫ y in 0..periodSixRep b, rho y at hf
  rw [hr] at hf hp
  rw [hf, hp]
  exact integral_rho_from_zero_on_period (periodSixRep_nonneg b) (periodSixRep_lt b).le

/-- Exact integral of the discrepancy between arbitrary endpoints. -/
theorem integral_rho (a b : ℝ) : (∫ y in a..b, rho y) = primitive b - primitive a := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (rho_intervalIntegrable 0 a) (rho_intervalIntegrable a b)
  rw [integral_rho_from_zero, integral_rho_from_zero] at h
  linarith

end MobiusBand
