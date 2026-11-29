import DivisorPairBounds

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace FourHarmonic
open DivisorPair
noncomputable section

/-- The smooth part of one orientation of the strip-against-all sum. -/
def harmonicPart (t : ℕ) : ℝ :=
  ∑ a ∈ Ioc (39*(t.sqrt/4)/40) (t.sqrt/4),
    mu a * (H (t/a) - H (t/(2*a)) - H (t/(3*a)))

private def rowPrefix (u m : ℕ) := ∑ a ∈ I m, mu a * H (u/a)

private lemma harmonic_gap {y z : ℕ} (hy : 0 < y) (hyz : y ≤ z) (hz : z ≤ 512*y) :
    |H z-H y|  ≤  512 := by
  have join := sum_Ioc_consecutive (fun k : ℕ => (k:ℝ)⁻¹) (Nat.zero_le y) hyz
  change H y + (∑ k ∈ Ioc y z, (k:ℝ)⁻¹) = H z at join
  rw [← join,add_sub_cancel_left,abs_of_nonneg (sum_nonneg (fun k _ => by positivity))]
  have cmp : (∑ k ∈ Ioc y z, (k:ℝ)⁻¹)  ≤  ∑ _k ∈ Ioc y z, (y:ℝ)⁻¹ := by
    apply sum_le_sum
    intro k hk
    exact inv_anti₀ (by exact_mod_cast hy) (by exact_mod_cast (mem_Ioc.mp hk).1.le)
  apply cmp.trans
  simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast hy : (0:ℝ) < y)]
  exact_mod_cast (show z-y  ≤  512*y by omega)

private lemma prefix_gap {m u : ℕ} (hm : 0 < m) (hlo : m*m ≤ u) (hhi : u ≤ 256*(m*m)) :
    |rowPrefix u m-A (m*m)|  ≤  512*(m:ℝ) := by
  unfold rowPrefix A
  rw [Nat.sqrt_eq,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _  ≤  ∑ _a ∈ I m, (512:ℝ) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ap,am⟩ := mem_Ioc.mp ha
      have ma : a ≤ m*m := le_trans am (by nlinarith)
      let y := m*m/a
      have yp : 0 < y := Nat.div_pos ma ap
      have yu : y ≤ u/a := Nat.div_le_div_right hlo
      have hlt : m*m < (y+1)*a := (Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_succ_self y)
      have ya : m*m  ≤  2*y*a := by
        have q : y+1 ≤ 2*y := by omega
        exact hlt.le.trans (Nat.mul_le_mul_right a q)
      have zu : u/a  ≤  512*y := by
        have ha' := Nat.div_mul_le_self u a
        apply Nat.le_of_mul_le_mul_right _ ap
        nlinarith [Nat.mul_le_mul_left 256 ya]
      have mb : |mu a| ≤ 1 := by
        change |((μ a:ℤ):ℝ)|  ≤  1
        exact_mod_cast abs_moebius_le_one (n:=a)
      rw [← mul_sub,abs_mul]
      calc
        _  ≤  1*512 := mul_le_mul mb (harmonic_gap yp yu zu) (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    _ = _ := by simp [I,mul_comm]

private lemma prefix_bound {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t : ℕ, |A t|  ≤  C*(t.sqrt:ℝ))
    {t m r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 3) (mx : m ≤ t.sqrt/4)
    (bm : t.sqrt  ≤  8*m+7) : |rowPrefix (t/r) m|  ≤  (C+512)*t.sqrt := by
  by_cases m0 : m=0
  · simp [m0,rowPrefix,I]
    positivity
  have mp : 0 < m := Nat.pos_of_ne_zero m0
  have h : r*(m*m)  ≤  t := by
    have h4 : 4*m  ≤  t.sqrt := by omega
    nlinarith [Nat.mul_le_mul h4 h4,Nat.sqrt_le t,Nat.mul_le_mul_right (m*m) hr']
  have lo : m*m ≤ t/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa [mul_comm] using h)
  have h8 : t.sqrt+1  ≤  16*m := by
    have q : 4*m ≤ t.sqrt := by omega
    omega
  have upper : t/r  ≤  256*(m*m) := (Nat.div_le_self ..).trans (by
    have q := Nat.mul_le_mul h8 h8
    have z := Nat.lt_succ_sqrt t
    nlinarith)
  have gap := prefix_gap mp lo upper
  have y := hc (m*m)
  rw [Nat.sqrt_eq] at y
  have mt : (m:ℝ) ≤ t.sqrt := by exact_mod_cast (show m ≤ t.sqrt by omega)
  calc
    |rowPrefix (t/r) m|  ≤  |rowPrefix (t/r) m - A (m*m)| + |A (m*m)| := by
      simpa using (abs_add_le (rowPrefix (t/r) m - A (m*m)) (A (m*m)))
    _  ≤  (C+512)*t.sqrt := by nlinarith [mul_le_mul_of_nonneg_left mt hC]

private def piece (t r : ℕ) :=
  ∑ a ∈ Ioc (39*(t.sqrt/4)/40) (t.sqrt/4), mu a * H (t/(r*a))

private theorem piece_sqrt {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t : ℕ, |A t|  ≤  C*(t.sqrt:ℝ))
    (t r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) : |piece t r|  ≤  2*(C+512)*t.sqrt := by
  let x := t.sqrt/4
  let l := 39*x/40
  have lx : l ≤ x := by dsimp [l]; omega
  have low : t.sqrt  ≤  8*l+7 := by dsimp [l,x]; omega
  have high : t.sqrt  ≤  8*x+7 := by dsimp [x]; omega
  have pl := prefix_bound hC hc hr hr' lx low
  have ph := prefix_bound hC hc hr hr' (m:=x) (le_refl _) high
  have q := sum_Ioc_consecutive (fun a : ℕ => mu a*H (t/r/a)) (Nat.zero_le l) lx
  have eqn : piece t r = rowPrefix (t/r) x - rowPrefix (t/r) l := by
    change (∑ a ∈ Ioc l x, mu a * H (t/(r*a))) = _
    simp only [Nat.div_div_eq_div_mul] at q
    simpa [rowPrefix,I,Nat.div_div_eq_div_mul] using (eq_sub_of_add_eq' q)
  rw [eqn]
  exact (abs_sub ..).trans (by linarith)

/-- The three harmonic sums together cost at most a constant times floor(sqrt(t))
at every cutoff, using the unconditional divisor-pair prefix estimate. -/
theorem harmonic_sqrt : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, |harmonicPart t|  ≤  C*(t.sqrt:ℝ) := by
  obtain ⟨C,hC,h⟩ := A_sqrt
  refine ⟨6*(C+512),by positivity,fun t => ?_⟩
  have one := piece_sqrt hC h t 1 (by decide) (by decide)
  have two := piece_sqrt hC h t 2 (by decide) (by decide)
  have three := piece_sqrt hC h t 3 (by decide) (by decide)
  have eqn : harmonicPart t = piece t 1 - piece t 2 - piece t 3 := by
    simp [harmonicPart,piece,mul_sub,sum_sub_distrib]
  rw [eqn]
  exact (abs_sub ..).trans (by linarith [abs_sub (piece t 1) (piece t 2)])

end
end FourHarmonic
