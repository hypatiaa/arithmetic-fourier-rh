import Orbit37
open Filter Topology WeierstrassCurve
namespace FVLT.Curve37
noncomputable section
set_option maxHeartbeats 1200000
def U (Q : E.Point) (n : ℕ) := ((2^n : ℕ) • Q).naiveHeight / 4^n
theorem zeroH : (0 : E.Point).naiveHeight = 0 := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  simp [Affine.Point.xRep]

theorem converges (Q : E.Point) : ∃ h, Tendsto (U Q) atTop (𝓝 h) := by
  obtain ⟨C,h⟩ := Affine.approx_parallelogram_law E
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_dist_le_of_summable (fun n => (C/4)*(1/4:ℝ)^n)
  · intro n
    have b := h ((2^n : ℕ) • Q) ((2^n : ℕ) • Q)
    rw [sub_self,zeroH,add_zero] at b
    unfold U
    rw [dist_comm,Real.dist_eq,pow_succ',mul_smul,two_smul,pow_succ,div_pow,one_pow]
    rw [abs_le] at b ⊢
    constructor <;> field_simp <;> linarith
  · exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left _

def H (Q : E.Point) := (converges Q).choose
theorem toH (Q : E.Point) : Tendsto (U Q) atTop (𝓝 (H Q)) := (converges Q).choose_spec

theorem parallelogram (Q R : E.Point) :
    H (Q+R) + H (Q-R) = 2*(H Q + H R) := by
  obtain ⟨C,h⟩ := Affine.approx_parallelogram_law E
  have hlim := (((toH (Q+R)).add (toH (Q-R))).sub
    (((toH Q).add (toH R)).const_mul 2)).abs
  have lim : Tendsto (fun n : ℕ => C / 4^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto' hlim lim fun n => ?_
  simp only [U,nsmul_add,nsmul_sub,← add_div,← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos (show (0:ℝ)<4^n by positivity)]
  exact div_le_div_of_nonneg_right (h _ _) (by positivity)

theorem quadratic (Q : E.Point) (n : ℕ) : H (n • Q) = (n:ℝ)^2 * H Q := by
  have hz : H 0 = 0 := by
    have h := parallelogram 0 0
    simp only [zero_add,sub_zero] at h
    linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [hz]
  | one => simp
  | more n ih j =>
    have h := parallelogram ((n+1) • Q) Q
    rw [← succ_nsmul,show (n+1) • Q - Q = n • Q by rw [succ_nsmul,add_sub_cancel_right],ih,j] at h
    push_cast at *
    linarith

#print axioms toH
#print axioms quadratic
end
end FVLT.Curve37
