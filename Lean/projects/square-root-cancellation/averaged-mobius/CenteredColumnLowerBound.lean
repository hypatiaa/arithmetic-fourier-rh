import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The centered Farey columns and their low-quotient direction. -/

open Finset

namespace FareyGramObstruction

/-- The midpoint of the nonzero residues at denominator q. -/
noncomputable def center (q : ℕ) : ℝ := ((q : ℝ) - 1) / (2 * q)

/-- The actual centered column, indexed by positive multiples through j. -/
noncomputable def column (q j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range j, (Int.fract (((k : ℝ) + 1) * x) - center q)

theorem column_one (q : ℕ) (x : ℝ) : column q 1 x = Int.fract x - center q := by
  simp [column]

theorem column_two (q : ℕ) (x : ℝ) :
    column q 2 x = Int.fract x - center q + (Int.fract (2*x) - center q) := by
  simp [column, Finset.sum_range_succ]
  norm_num
  ring

/-- The centers cancel in the direction (2, -1). -/
theorem mixed_column (q : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    2 * column q 1 x - column q 2 x = x - Int.fract (2*x) := by
  rw [column_one, column_two, Int.fract_eq_self.mpr ⟨hx.le, hx'⟩]
  ring

theorem abs_fract_difference {x : ℝ} (hx : 1/4 ≤ x) (hx' : x ≤ 3/4) :
    (1/4 : ℝ) ≤ |x - Int.fract (2*x)| := by
  by_cases h : x < 1/2
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, abs_of_nonpos (by linarith)]
    linarith
  · have hf : ⌊2*x⌋ = (1 : ℤ) := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [Int.fract, hf, Int.cast_one, abs_of_nonneg (by linarith)]
    linarith

/-- The first column stays inside the centered residue interval. -/
theorem abs_column_one_le {a q : ℕ} (ha : 1 ≤ a) (haq : a < q) :
    |column q 1 ((a : ℝ)/q)| ≤ center q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have haq' : (a : ℝ) < q := by exact_mod_cast haq
  have hnext : (a : ℝ) + 1 ≤ q := by exact_mod_cast (show a + 1 ≤ q by omega)
  have htop : (a : ℝ) ≤ (q : ℝ) - 1 := by linarith
  rw [column_one, Int.fract_eq_self.mpr ⟨div_nonneg ha0 hq.le, (div_lt_one hq).2 haq'⟩]
  apply abs_le.mpr
  constructor
  · have h := div_nonneg ha0 hq.le
    linarith
  · have h := div_le_div_of_nonneg_right htop hq.le
    have he : ((q : ℝ)-1)/q = 2 * center q := by unfold center; ring
    rw [he] at h
    linarith

theorem center_lt_half {q : ℕ} (hq : 0 < q) : center q < 1/2 := by
  unfold center
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

/-- A block population of at least four makes the bounded first column
smaller than half of the explicit low-quotient direction. -/
theorem central_column_energy {a q s : ℕ} (ha : 1 ≤ a) (haq : a < q)
    (hl : (1/4 : ℝ) ≤ (a : ℝ)/q) (hh : (a : ℝ)/q ≤ 3/4) (hs : 4 ≤ s) :
    ((s : ℝ)/8)^2 ≤
      (((s : ℝ)+1+ (s : ℝ)) * column q 1 ((a : ℝ)/q) -
        (s : ℝ) * column q 2 ((a : ℝ)/q))^2 := by
  let x : ℝ := (a : ℝ)/q
  have hx : 0 < x := by linarith
  have hx' : x < 1 := by linarith
  have hq : 0 < q := by omega
  have hc := (abs_column_one_le ha haq).trans_lt (center_lt_half hq)
  have hd := abs_fract_difference hl hh
  let v : ℝ := (s : ℝ) * (x - Int.fract (2*x))
  let w : ℝ := column q 1 x
  have hv : (s : ℝ)/4 ≤ |v| := by
    dsimp only [v]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    convert mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) s) using 1
    ring
  have ht : |v| ≤ |v+w| + |w| := by
    have he : v = v+w-w := by ring
    calc |v| = |v+w-w| := congrArg abs he
      _ ≤ _ := abs_sub _ _
  have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hlow : (s : ℝ)/8 ≤ |v+w| := by
    change |w| < 1/2 at hc
    linarith
  have hencode :
      ((s : ℝ)+1+(s : ℝ)) * column q 1 x - (s : ℝ) * column q 2 x = v+w := by
    dsimp only [v, w]
    rw [← mixed_column q hx hx']
    ring
  change ((s : ℝ)/8)^2 ≤
    (((s : ℝ)+1+(s : ℝ)) * column q 1 x - (s : ℝ) * column q 2 x)^2
  rw [hencode, ← sq_abs (v+w)]
  exact pow_le_pow_left₀ (by positivity) hlow 2

end FareyGramObstruction
