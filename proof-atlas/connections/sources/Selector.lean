import Crossings
namespace AtlasPairs.SupercharUnconditional.FixedHeight.Crossings
open Finset Sweep
noncomputable section

theorem pairChanges {a b : ℕ} (hab : a ≤ b) (u : ℕ → ℝ)
    (ha : u a = 0) (hb : u b = 0) :
    ∑ n ∈ Ico a b, (u n - u (n+1))*energy (n+1) =
    ∑ n ∈ Ico a b, u n * (energy (n+1) - energy n) := by
  have h := sum_Ico_sub (fun n => u n * energy n) hab
  simp only [ha,hb,zero_mul,sub_zero] at h
  rw [sum_sub_distrib] at h
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  rw [sub_eq_zero.mp h]

theorem jumpBound {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*(Sweep.core 1 (n+1) - Sweep.core 1 n)^2 ≤ 9/((n:ℝ)+1) := by
  have h := Sweep.core_move 1 hn (Nat.le_succ n)
  push_cast at h
  rw [show (n:ℝ)+1-n = 1 by ring, mul_one] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  refine (mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ n)).trans ?_
  field_simp
  linarith

theorem localError {n b : ℕ} (hb : 0 < b) (hle : b ≤ n)
    {D A B : ℝ} (hc : |Sweep.core 1 n| ≤ D) (hs : |Sweep.core 1 (n+1)| ≤ D)
    (ho : |old n + Sweep.gate 1 n| ≤ A) (hw : (n:ℝ)-b ≤ B) :
    |energy (n+1) - energy n - 2 * Sweep.gate 1 n * Sweep.core 1 b| ≤
    D^2 + (9 + 4*A*D + 6*B)/(n:ℝ) := by
  have hn := hb.trans_le hle
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha := (abs_nonneg _).trans ho
  have hd := (abs_nonneg _).trans hc
  have hm := Sweep.core_move 1 hb hle
  have hL : |loss n| ≤ D^2 + 9/(n:ℝ) := by
    rw [abs_of_nonneg (loss_nonneg n)]
    have z := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at z
    exact add_le_add z ((jumpBound hn).trans
      (div_le_div_of_nonneg_left (by norm_num) hn' (by linarith)))
  have hC : |carry n| ≤ 4*A*D/(n:ℝ) := by
    unfold carry
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
      abs_of_pos (by positivity : (0:ℝ)<n+1)]
    exact (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 4)) hc (abs_nonneg _)
      (by positivity)) (by positivity : (0:ℝ) ≤ n+1)).trans
      (div_le_div_of_nonneg_left (by positivity) hn' (by linarith))
  have hM : |2*Sweep.gate 1 n*(Sweep.core 1 n-Sweep.core 1 b)| ≤ 6*B/(n:ℝ) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (Sweep.gate_cap 1 n)
      (by norm_num : (0:ℝ) ≤ 2)) hm (abs_nonneg _) (by norm_num)).trans
    field_simp
    linarith
  rw [show energy (n+1) - energy n - 2 * Sweep.gate 1 n * Sweep.core 1 b =
      loss n - carry n + 2*Sweep.gate 1 n*(Sweep.core 1 n-Sweep.core 1 b) by linarith [energy_step hn]]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add hL hC)) hM).trans
  exact le_of_eq (by ring)

theorem blockBound (S : Finset ℕ) {b : ℕ} (hb : 0 < b)
    {D A B : ℝ} (hc : |Sweep.core 1 b| ≤ D)
    (hh : ∀ n ∈ S, b ≤ n ∧ |Sweep.core 1 n| ≤ D ∧ |Sweep.core 1 (n+1)| ≤ D ∧
      |old n + Sweep.gate 1 n| ≤ A ∧ (n:ℝ)-b ≤ B) :
    |∑ n ∈ S, (energy (n+1) - energy n)| ≤
      2*|∑ n ∈ S, Sweep.gate 1 n| *D + ∑ n ∈ S, (D^2 + (9+4*A*D+6*B)/(n:ℝ)) := by
  let f (n : ℕ) := energy (n+1) - energy n
  let g (n : ℕ) := 2 * Sweep.gate 1 n * Sweep.core 1 b
  change |∑ n ∈ S, f n| ≤ _
  rw [show ∑ n ∈ S, f n = (∑ n ∈ S, g n) + ∑ n ∈ S, (f n-g n) by
    rw [← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · unfold g
    rw [← sum_mul,← mul_sum,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hu,hv,ho,hw⟩ := hh i hi
    exact localError hb hl hu hv ho hw

end
end AtlasPairs.SupercharUnconditional.FixedHeight.Crossings
