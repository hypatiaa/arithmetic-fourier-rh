import Curve37
open Filter Topology
namespace FVLT.Curve37

def dbl (v : ℤ × ℤ) : ℤ × ℤ :=
  let (a,d) := v
  (a^4+2*a^2*d^2-2*a*d^3+d^4,4*a^3*d-4*a*d^3+d^4)
def six := dbl (dbl (dbl (dbl (dbl (dbl (0,1))))))
def size6 := max six.1.natAbs six.2.natAbs

theorem bezout (a d : ℤ) :
    let (f,g) := dbl (a,d)
    (-48*a^2*d+64*d^3)*f+(12*a^3+20*a*d^2-27*d^3)*g = 37*d^7 ∧
    (37*a^3+4*a^2*d-26*a*d^2+6*d^3)*f+(-a^3-12*a^2*d+14*a*d^2-6*d^3)*g = 37*a^7 := by
  dsimp [dbl]
  constructor <;> ring

set_option maxHeartbeats 2000000 in
theorem sixth : 2^301 ≤ size6 ∧ Nat.Coprime six.1.natAbs six.2.natAbs := by
  decide +kernel

theorem height6 : (1:ℝ)/20 < (Real.log size6 - 2)/4^6 := by
  have h : (2:ℝ)^301 ≤ size6 := by exact_mod_cast sixth.1
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h'
  push_cast at h'
  linarith [Real.log_two_gt_d9]

/-- A one-sided uniform duplication error suffices. -/
theorem heightLimit (u : ℕ → ℝ) (H : ℝ)
    (seed : u 6 = Real.log size6)
    (step : ∀ n ≥ 6, 4*u n - 6 ≤ u (n+1))
    (lim : Tendsto (fun n => u n / 4^n) atTop (𝓝 H)) : 1/20 < H := by
  have lower (n : ℕ) (hn : 6 ≤ n) :
      (Real.log size6 - 2)/4^6 ≤ (u n - 2)/4^n := by
    induction n, hn using Nat.le_induction with
    | base => rw [seed]
    | succ n hn ih =>
      apply ih.trans
      rw [pow_succ, div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right (by linarith [step n hn]) (by positivity)
  apply height6.trans_le
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop 6] with n hn
  exact (lower n hn).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

noncomputable def cubic (x : ℝ) := 4*x^3-4*x+1

theorem roots :
    (∃ x ∈ Set.Ioo (-(6:ℝ)/5) (-1), cubic x = 0) ∧
    (∃ x ∈ Set.Ioo ((1:ℝ)/5) (3/10), cubic x = 0) ∧
    (∃ x ∈ Set.Ioo ((4:ℝ)/5) (9/10), cubic x = 0) := by
  have hc : Continuous cubic := by unfold cubic; fun_prop
  refine ⟨intermediate_value_Ioo (by norm_num) hc.continuousOn ?_,
    intermediate_value_Ioo' (by norm_num) hc.continuousOn ?_,
    intermediate_value_Ioo (by norm_num) hc.continuousOn ?_⟩ <;>
    norm_num [Set.mem_Ioo,cubic]

theorem period {a c M : ℝ} (lo : -(6:ℝ)/5 < c) (hi : a < 9/10)
    (pos : 0 < M) (agm : M ≤ Real.sqrt (a-c)) : 4 < 2*Real.pi/M := by
  have h : Real.sqrt (a-c) < 3/2 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ)<3/2)]
    linarith
  rw [lt_div_iff₀ pos]
  linarith [Real.pi_gt_three]

#print axioms bezout
#print axioms sixth
#print axioms heightLimit
#print axioms roots
#print axioms period
end FVLT.Curve37
