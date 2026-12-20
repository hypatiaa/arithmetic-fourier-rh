import Canonical37
import Coordinates37
namespace FVLT.Curve37
open Filter Topology WeierstrassCurve
noncomputable section
set_option maxHeartbeats 1200000

theorem lowerStep (Q : E.Point) : 4*Q.naiveHeight-6 ≤ (Q+Q).naiveHeight := by
  obtain ⟨k,hk,e⟩ := scaled Q
  obtain ⟨cop,hpos,r⟩ := reprXY Q
  rw [r,(reprXY (Q+Q)).2.2]
  rcases lt_or_gt_of_ne (show k ≠ 0 by intro z; rw [z] at hk; norm_num at hk) with h|h
  · have t := reducedStep (b := -A (Q+Q)) (c := -B (Q+Q)) cop hpos (neg_pos.mpr h)
      (by simpa using e)
    simpa [heightSize] using t
  exact reducedStep cop hpos h e

theorem upperPoly (x y : ℝ) (M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    max |x^4+2*x^2*y^2-2*x*y^3+y^4| |4*x^3*y-4*x*y^3+y^4| ≤ 9*M^4 := by
  have p := (abs_nonneg x).trans hx
  have t : |x^2*y^2| ≤ M^2*M^2 := by rw [abs_mul,abs_pow,abs_pow]; gcongr
  have v : |x*y^3| ≤ M*M^3 := by rw [abs_mul,abs_pow]; gcongr
  have w : |x^3*y| ≤ M^3*M := by rw [abs_mul,abs_pow]; gcongr
  have i : |x^4| ≤ M^4 := by rw [abs_pow]; gcongr
  have j : |y^4| ≤ M^4 := by rw [abs_pow]; gcongr
  rw [max_le_iff,abs_le,abs_le]
  rw [abs_le] at t v w i j
  constructor <;> constructor <;> linarith [show 0 ≤ M^4 by positivity]

theorem upperStep (Q : E.Point) : (Q+Q).naiveHeight ≤ 4*Q.naiveHeight+6 := by
  obtain ⟨k,hk,e⟩ := scaled Q
  have kn : k ≠ 0 := by intro z; rw [z] at hk; norm_num at hk
  have kl : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs kn
  have g : heightSize (dbl (A Q,B Q)).1 (dbl (A Q,B Q)).2 ≤ 9*heightSize (A Q) (B Q)^4 := by
    unfold dbl heightSize
    push_cast
    exact upperPoly _ _ _ (le_max_left _ _) (le_max_right _ _)
  rw [e] at g
  have l : heightSize (A (Q+Q)) (B (Q+Q)) ≤ 9*heightSize (A Q) (B Q)^4 := by
    apply le_trans _ g
    simp only [heightSize,Int.cast_mul,abs_mul]
    exact max_le_max (le_mul_of_one_le_left (abs_nonneg _) kl)
      (le_mul_of_one_le_left (abs_nonneg _) kl)
  have h := Real.log_le_log (reprXY (Q+Q)).2.1 l
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (reprXY Q).2.1.ne'),Real.log_pow] at h
  rw [(reprXY Q).2.2,(reprXY (Q+Q)).2.2]
  have c : Real.log 9 < 6 := by
    have u := Real.log_le_log (by norm_num : (0:ℝ)<9) (by norm_num : (9:ℝ) ≤ 2^4)
    rw [Real.log_pow] at u
    norm_num at u
    linarith [Real.log_two_lt_d9]
  norm_num at h
  linarith

theorem compareH (Q : E.Point) : |H Q - Q.naiveHeight| ≤ 2 := by
  apply le_of_tendsto' (((toH Q).sub_const Q.naiveHeight).abs)
  intro n
  unfold U
  rw [abs_le,sub_le_iff_le_add, le_sub_iff_add_le, le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  suffices (Q.naiveHeight-2)*4^n+2 ≤ ((2^n:ℕ) • Q).naiveHeight ∧
      ((2^n:ℕ) • Q).naiveHeight ≤ (Q.naiveHeight+2)*4^n-2 by constructor <;> linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (2:ℕ),mul_smul,two_smul,pow_succ]
    constructor <;> linarith [upperStep ((2^n:ℕ) • Q),lowerStep ((2^n:ℕ) • Q)]

#print axioms compareH
end
end FVLT.Curve37
