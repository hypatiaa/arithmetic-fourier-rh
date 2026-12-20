import Global37
import Multiples37
namespace FVLT.Curve37
open WeierstrassCurve Affine.Point
set_option exponentiation.threshold 500
set_option maxHeartbeats 1800000

theorem precise : ((64:ℕ) • P).naiveHeight = Real.log size6 := by
  rw [mult64,naiveHeight_eq_logHeight₁,Height.logHeight₁_eq_log_mulHeight₁,
    Rat.mulHeight₁_eq_max]
  congr 2
  decide +kernel

theorem HP : 1/20 < H P ∧ H P < 3/50 := by
  have r := compareH ((64:ℕ) • P)
  rw [quadratic,precise,abs_le] at r
  have hi : size6 ≤ 2^302 := by decide +kernel
  have hp : 0 < size6 := lt_of_lt_of_le (by decide) sixth.1
  have t := Real.log_le_log (show (0:ℝ)<size6 by positivity)
    (show (size6:ℝ) ≤ 2^302 by exact_mod_cast hi)
  rw [Real.log_pow] at t
  norm_num at t r
  constructor
  · linarith [height6]
  · linarith [Real.log_two_lt_d9]

theorem Hzero : H 0 = 0 := by simpa using quadratic P 0

theorem Hneg (Q : E.Point) : H (-Q) = H Q := by
  have t := parallelogram 0 Q
  rw [zero_add,zero_sub,Hzero] at t
  linarith

theorem minimal (Q : E.Point) (hn : Q ≠ 0) : H P ≤ H Q := by
  by_contra! lt
  have small : Q.naiveHeight < Real.log 8 := by
    have l : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
    have j := abs_le.mp (compareH Q)
    linarith [HP.2,Real.log_two_gt_d9]
  cases Q with
  | zero => exact hn rfl
  | some x y h =>
    rw [naiveHeight_eq_logHeight₁,Height.logHeight₁_eq_log_mulHeight₁,
      Rat.mulHeight₁_eq_max] at small
    change Real.log (↑(max x.num.natAbs x.den) : ℝ) < _ at small
    have bd : max x.num.natAbs x.den < 8 := by
      by_contra! le
      exact small.not_ge (Real.log_le_log (by norm_num) (by exact_mod_cast le))
    obtain ⟨n,hn',e⟩ := smallMult h (max_lt_iff.mp bd).1 (max_lt_iff.mp bd).2
    have ht : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn')
    have hlo := mul_le_mul_of_nonneg_right ht (show 0 ≤ H P by linarith [HP.1])
    rcases e with e|e
    · rw [e,quadratic] at lt; linarith
    · rw [e,Hneg,quadratic] at lt; linarith

theorem torsionFree (Q : E.Point) (n : ℕ) (hn : n ≠ 0) (h : n • Q = 0) : Q = 0 := by
  by_contra hq
  have pos : 0 < H Q := by linarith [minimal Q hq,HP.1]
  have t := quadratic Q n
  rw [h,Hzero] at t
  exact (show 0 < (n:ℝ)^2*H Q by positivity).ne t

theorem primitive (Q : E.Point) (n : ℕ) (h : n • Q = P) : n = 1 := by
  have hn : n ≠ 0 := by intro e; rw [e,zero_nsmul] at h; exact nonzero h.symm
  have hq : Q ≠ 0 := by intro e; rw [e,nsmul_zero] at h; exact nonzero h.symm
  have j := quadratic Q n
  rw [h] at j
  by_contra he
  have ha : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hb := mul_lt_mul_of_pos_right (show 1 < (n:ℝ)^2 by nlinarith) (show 0 < H Q by linarith [minimal Q hq,HP.1])
  linarith [minimal Q hq]

#print axioms precise
#print axioms HP
#print axioms torsionFree
#print axioms primitive
end FVLT.Curve37
