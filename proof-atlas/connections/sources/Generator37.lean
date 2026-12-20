import Primitive37
namespace FVLT.Curve37
theorem integralQuadratic (Q : E.Point) (k : ℤ) :
    H (k • Q) = (k:ℝ)^2 * H Q := by
  cases k with
  | ofNat n => simpa using quadratic Q n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,neg_smul,Hneg,natCast_zsmul,quadratic]
    push_cast
    ring

theorem generates (rank : Module.finrank ℤ E.Point = 1) (Q : E.Point) :
    ∃ n : ℤ, n • P = Q := by
  have dep : ¬LinearIndependent ℤ ![Q,P] := by
    intro h
    have t := h.cardinal_le_rank
    have hr : Module.rank ℤ E.Point = 1 := Cardinal.toNat_eq_one.mp rank
    rw [hr] at t
    norm_num at t
  rw [LinearIndependent.pair_iff] at dep
  push Not at dep
  obtain ⟨s,t,h,ne⟩ := dep
  have hp : 0 < H P := by linarith [HP.1]
  have hs : s ≠ 0 := by
    intro he
    have ht : t ≠ 0 := by tauto
    rw [he,zero_smul,zero_add] at h
    have eq := integralQuadratic P t
    rw [h,Hzero] at eq
    exact (show 0 < (t:ℝ)^2*H P by positivity).ne eq
  let R := Q + (t/s) • P
  have red : s • R = -((t%s) • P) := by
    apply eq_neg_of_add_eq_zero_left
    unfold R
    rw [zsmul_add,← mul_zsmul,add_assoc,← add_zsmul,add_comm (s*(t/s)),Int.emod_add_mul_ediv]
    exact h
  have rz : R = 0 := by
    by_contra nr
    have lo := minimal R nr
    have a := integralQuadratic R s
    rw [red,Hneg,integralQuadratic] at a
    have lt : |((t%s:ℤ):ℝ)| < |(s:ℝ)| := by
      exact_mod_cast (show |t%s| < |s| by rw [abs_of_nonneg (Int.emod_nonneg t hs)]; exact Int.emod_lt_abs t hs)
    have u := mul_lt_mul_of_pos_right (sq_lt_sq.mpr lt) hp
    linarith [mul_le_mul_of_nonneg_left lo (sq_nonneg (s:ℝ))]
  exact ⟨-(t/s),by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left rz).symm⟩

#print axioms generates
end FVLT.Curve37
