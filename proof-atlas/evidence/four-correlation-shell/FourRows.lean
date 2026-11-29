import DivisorPair

open Finset ArithmeticFunction DivisorPair
noncomputable section
namespace FourRows

def J (B u : ℕ) : ℝ := ∑ b ∈ I B, mu b * K (u/b)
def tailMu (B u : ℕ) : ℝ := ∑ b ∈ Ioc B u, mu b
def harmonicRow (u : ℕ) : ℝ := H u - H (u/2) - H (u/3)
def correlation (B t j : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ a ∈ s, mu a * tailMu B ((t/a)/j)

/-- Dirichlet inversion restores the unrestricted harmonic row. -/
theorem full_row (u : ℕ) : J u u = H u := by
  have inv : mu*Z=1 := coe_moebius_mul_coe_zeta
  have eq : mu*(recip*Z)=recip := by
    calc mu*(recip*Z) = (mu*Z)*recip := by ring
         _ = recip := by rw [inv,one_mul]
  have h := congrArg (fun f => pref f u) eq
  simpa only [J,H,K,pref,sum_Ioc_mul_eq_sum_sum] using h

private lemma split_row {B cap u : ℕ} (Bcap : B≤cap) (ucap : u≤cap) :
    J B u + ∑ b ∈ Ioc B cap, mu b * K (u/b) = H u := by
  rw [J,sum_Ioc_consecutive _ (Nat.zero_le B) Bcap,← full_row,J]
  symm
  apply sum_subset_zero_on_sdiff (Ioc_subset_Ioc_right ucap)
  · intro b hb
    obtain ⟨hc,hu⟩ := mem_sdiff.mp hb
    have h : u<b := by
      have hb0 := (mem_Ioc.mp hc).1
      by_contra! h'
      exact hu (mem_Ioc.mpr ⟨hb0,h'⟩)
    simp [Nat.div_eq_of_lt h,K,pref,I]
  · simp

private def indicator (q j : ℕ) : ℝ := if j≤q then 1 else 0

private lemma kernel_four {q : ℕ} (hq : q≤4) :
    K q - K (q/2) - K (q/3) =
      indicator q 1 + indicator q 2/2 + indicator q 3/3 + indicator q 4/4 := by
  have k0 : K 0 = 0 := by simp [K,pref,I]
  have k1 : K 1 = 1 := by rw [K_eq,show I 1={1} by decide]; norm_num
  have k2 : K 2 = 5/2 := by rw [K_eq,show I 2={1,2} by decide]; norm_num
  have k3 : K 3 = 23/6 := by rw [K_eq,show I 3={1,2,3} by decide]; norm_num
  have k4 : K 4 = 67/12 := by rw [K_eq,show I 4={1,2,3,4} by decide]; norm_num
  interval_cases q <;> norm_num [indicator,k0,k1,k2,k3,k4]

private lemma sum_indicator {B cap u j : ℕ} (ucap : u≤cap) (hj : 0<j) :
    (∑ b ∈ Ioc B cap, mu b * indicator (u/b) j) = tailMu B (u/j) := by
  unfold tailMu
  have h : ∀ b ∈ Ioc B cap, mu b * indicator (u/b) j =
      if b≤u/j then mu b else 0 := by
    intro b hb
    have hb0 : 0<b := lt_of_le_of_lt (Nat.zero_le B) (mem_Ioc.mp hb).1
    have e : j≤u/b ↔ b≤u/j := by
      rw [Nat.le_div_iff_mul_le hb0,Nat.le_div_iff_mul_le hj,Nat.mul_comm]
    simp [indicator,e,mul_ite]
  rw [sum_congr rfl h,← sum_filter]
  congr 1
  ext b
  have lim : u/j≤cap := (Nat.div_le_self ..).trans ucap
  simp only [mem_filter,mem_Ioc]
  omega

/-- All three row tails collapse to four actual sums beyond B. -/
theorem three_row_four {B u : ℕ} (hu : u < 5*(B+1)) :
    J B u - J B (u/2) - J B (u/3) = harmonicRow u -
      (tailMu B u + tailMu B (u/2)/2 + tailMu B (u/3)/3 + tailMu B (u/4)/4) := by
  let cap := max B u
  have hB : B≤cap := le_max_left ..
  have hU : u≤cap := le_max_right ..
  have h1 := split_row hB hU
  have h2 := split_row hB ((Nat.div_le_self u 2).trans hU)
  have h3 := split_row hB ((Nat.div_le_self u 3).trans hU)
  have sums : (∑ b ∈ Ioc B cap, mu b * K (u/b)) -
      (∑ b ∈ Ioc B cap, mu b * K ((u/2)/b)) -
      (∑ b ∈ Ioc B cap, mu b * K ((u/3)/b)) =
      tailMu B u + tailMu B (u/2)/2 + tailMu B (u/3)/3 + tailMu B (u/4)/4 := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    trans ∑ b ∈ Ioc B cap, (mu b * indicator (u/b) 1 +
      mu b * indicator (u/b) 2 / 2 + mu b * indicator (u/b) 3 / 3 +
      mu b * indicator (u/b) 4 / 4)
    · apply sum_congr rfl
      intro b hb
      have lo := (mem_Ioc.mp hb).1
      have bp : 0<b := by omega
      have bound : u/b≤4 := by
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul bp).mpr
        omega
      rw [show u/2/b=u/b/2 by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm],
          show u/3/b=u/b/3 by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm]]
      linear_combination mu b * kernel_four bound
    · simp only [sum_add_distrib,← sum_div]
      rw [sum_indicator hU (by decide : 0<1),sum_indicator hU (by decide : 0<2),
        sum_indicator hU (by decide : 0<3),sum_indicator hU (by decide : 0<4),Nat.div_one]
  unfold harmonicRow
  linarith

theorem sum_four (B t : ℕ) (s : Finset ℕ) (h : ∀ a∈s, t/a < 5*(B+1)) :
    (∑ a ∈ s, mu a * (J B (t/a) - J B (t/a/2) - J B (t/a/3))) =
    (∑ a ∈ s, mu a * harmonicRow (t/a)) -
    (correlation B t 1 s + correlation B t 2 s/2 + correlation B t 3 s/3 +
      correlation B t 4 s/4) := by
  simp_rw [sum_congr rfl (fun a ha => congrArg (fun z => mu a*z) (three_row_four (h a ha)))]
  simp [correlation,mul_sub,mul_add,← mul_div_assoc,sum_add_distrib,sum_sub_distrib,← sum_div]

end FourRows
