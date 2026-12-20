import Mellin37
namespace FVLT.Curve37
noncomputable section
set_option maxHeartbeats 1800000
/-- Quadratic-character summand for (2y+1)^2 = 4x^3-4x+1. -/
def chi (p x : ℕ) : ℤ :=
  let r := (4*x^3+1+4*p-4*x)%p
  if r=0 then 0 else if (List.range p).any (fun y => y*y%p == r) then 1 else -1

def trace (p : ℕ) : ℤ :=
  if p=2 then -2 else if p=37 then -1 else -(∑ x ∈ Finset.range p, chi p x)

theorem traceBound (p : ℕ) : |(trace p:ℝ)| ≤ p := by
  unfold trace
  split
  · subst p; norm_num
  split
  · subst p; norm_num
  push_cast
  rw [abs_neg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ Finset.range p, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      unfold chi
      dsimp only
      split
      · norm_num
      split <;> norm_num
    _ = _ := by simp

def coeff (n : ℕ) : ℤ :=
  if _h : n ≤ 1 then n else
    let p := n.minFac
    let m := n/p
    trace p * coeff m - if p ≠ 37 ∧ p ∣ m then (p:ℤ)*coeff (m/p) else 0
termination_by n
decreasing_by
  all_goals
    have h1 := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    have h2 := Nat.div_lt_self (show 0 < n by omega) (show 1 < n.minFac by omega)
    first | exact h2 | exact lt_of_le_of_lt (Nat.div_le_self _ _) h2

theorem growth (n : ℕ) : |(coeff n:ℝ)| ≤ (n:ℝ)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff]
    split
    · interval_cases n <;> norm_num
    rename_i hn
    let p := n.minFac
    let m := n/p
    have hp : 2 ≤ p := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    have hm : m < n := Nat.div_lt_self (by omega) hp
    have hq : m/p < n := lt_of_le_of_lt (Nat.div_le_self _ _) hm
    have eq : (n:ℝ) = p*(m:ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
    have he : (2:ℝ) ≤ p := by exact_mod_cast hp
    have aux : (p:ℝ)*m^2 + p*(m:ℝ)^2 ≤ (n:ℝ)^2 := by
      rw [eq,mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right (show (p:ℝ)*2 ≤ (p:ℝ)^2 by nlinarith) (sq_nonneg (m:ℝ))]
    dsimp only
    rw [Int.cast_sub,Int.cast_mul]
    apply (abs_sub _ _).trans
    apply le_trans _ aux
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_mul (traceBound p) (ih _ hm) (abs_nonneg _) (by positivity)
    · split
      · rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤p)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (ih _ hq).trans
        gcongr
        exact Nat.div_le_self _ _
      · simp; positivity

theorem initial : coeff 1 = 1 ∧ coeff 2 = -2 ∧ coeff 3 = -3 ∧ coeff 4 = 2 := by
  have u : coeff 1 = 1 := by rw [coeff]; norm_num
  have v : coeff 2 = -2 := by rw [coeff]; norm_num [show Nat.minFac 2 = 2 by decide,trace,u]
  have w : coeff 3 = -3 := by
    rw [coeff]
    norm_num [Nat.prime_three.minFac_eq,u,show trace 3 = -3 by decide]
  have z : coeff 4 = 2 := by rw [coeff]; norm_num [show Nat.minFac 4 = 2 by decide,v,u,trace]
  exact ⟨u,v,w,z⟩

#print axioms growth
#print axioms initial
end
end FVLT.Curve37
