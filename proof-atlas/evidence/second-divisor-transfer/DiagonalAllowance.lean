import SecondTransfer
open Finset
noncomputable section
namespace SecondTransfer
open DivisorPair OuterPayment

/-- Negative part of the actual second-outer diagonal inside the first reduced kernel. -/
def negDiag (t : ℕ) := ∑ a ∈ outer (t.sqrt/2),
  (mu a)^2 * max 0 (-reducedKernel t t.sqrt a a)

private theorem nonnegK (q : ℕ) : 0≤K q := by
  rw [K_eq]
  exact sum_nonneg (fun j _ => by positivity)

private theorem mult_count {B a : ℕ} (ha : a ∈ outer (B/2)) : #(multiples B a)≤2 := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp ha
  have sub : multiples B a ⊆ {2*a,3*a} := by
    intro n hn
    obtain ⟨hr,⟨k,rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨nl,nu⟩ := mem_Ioc.mp hr
    have k4 : k<4 := by
      by_contra! h
      have := Nat.mul_le_mul_left a h
      omega
    interval_cases k <;> simp_all <;> omega
  exact (card_le_card sub).trans (Finset.card_insert_le .. |>.trans (by simp))

theorem diagonal_loss_at_most {t a : ℕ} (ha : a ∈ outer (t.sqrt/2)) :
    max 0 (-reducedKernel t t.sqrt a a) ≤ 4*K 8 := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp ha
  have ai : a∈inner t.sqrt := mem_Ioc.mpr ⟨by omega,hi⟩
  have capacity := (entry_budget rfl ai ai).2
  have kpos := nonnegK (t/(a*a))
  have term (n : ℕ) (hn : n ∈ multiples t.sqrt a) : K (t/(a*n)) ≤ K 8 := by
    have lb := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have p : 0<a*n := Nat.mul_pos (by omega) (by omega)
    have g := Nat.mul_le_mul (show t.sqrt+1≤4*a by omega) (show t.sqrt+1≤2*n by omega)
    have h := Nat.lt_succ_sqrt t
    have v : t/(a*n)<8 := (Nat.div_lt_iff_lt_mul p).mpr (by nlinarith)
    simpa using (MobiusCapacity.scaled_kernel (c:=1) (k:=t/(a*n)) (q:=8) (by omega))
  have s := sum_le_sum term
  simp only [sum_const,nsmul_eq_mul] at s
  have c : (#(multiples t.sqrt a):ℝ)≤2 := by exact_mod_cast mult_count ha
  unfold reducedKernel
  simp only [Nat.mul_comm _ a]
  exact max_le (by linarith [nonnegK 8]) (by linarith [mul_le_mul_of_nonneg_right c (nonnegK 8)])

theorem negDiag_sqrt (t : ℕ) : negDiag t ≤ 4*K 8*(t.sqrt:ℝ) := by
  have hh : ∀ a ∈ outer (t.sqrt/2), mu a ^ 2 * max 0 (-reducedKernel t t.sqrt a a) ≤ 4*K 8 := by
    intro a ha
    have u : |mu a|≤1 := by
      change |((ArithmeticFunction.moebius a:ℤ):ℝ)|≤1
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=a)
    have sqle := mul_self_le_mul_self (abs_nonneg _) u
    have le : mu a^2 ≤ 1 := by simpa [← sq,sq_abs] using sqle
    exact (mul_le_of_le_one_left (le_max_left 0 _) le).trans (diagonal_loss_at_most ha)
  have bound := sum_le_sum hh
  simp only [sum_const,nsmul_eq_mul] at bound
  have n : #(outer (t.sqrt/2)) ≤ t.sqrt := by simp [outer,Nat.card_Ioc]; omega
  exact bound.trans (by nlinarith [mul_le_mul_of_nonneg_right (show (#(outer (t.sqrt/2)):ℝ)≤t.sqrt by exact_mod_cast n) (show 0≤4*K 8 by linarith [nonnegK 8])])

theorem full_after_diagonal {t : ℕ} (ht : 4≤t.sqrt) :
    R t = - firstSquares t - (secondForm t + negDiag t) - (diagonal t - negDiag t) := by
  rw [second_identity ht]; ring

/-- Propagate the squarefree counting error through signed bin weights. The
pointwise bin envelopes and their rational totals are supplied by the Sage certificate. -/
theorem signed_bin_bound {ι : Type*} (s : Finset ι) (d g count : ι → ℝ) (mass err : ℝ)
    (counts : ∀ i∈s, |count i-mass|≤err) (hd : ∀ i∈s, 0≤d i) (hg : ∀ i∈s, 0≤g i) :
    mass*(∑ i ∈ s, (d i-g i))-err*(∑ i ∈ s, (d i+g i)) ≤ ∑ i ∈ s,count i*(d i-g i) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨lo,up⟩ := abs_le.mp (counts i hi)
  nlinarith [mul_le_mul_of_nonneg_right lo (hd i hi),mul_le_mul_of_nonneg_right up (hg i hi)]

/-- Final numerical implication of the bin proof, with its analytic lower
bound explicit as a hypothesis. -/
theorem cover_from_bin_estimate {t : ℕ} (big : 10^14 ≤ t.sqrt) {ρ : ℝ} (dens : 3/5 ≤ ρ)
    (bins : ρ*(129011/256000)*(t.sqrt:ℝ) -
      (3991131/250)*Real.sqrt (t.sqrt:ℝ) ≤ diagonal t-negDiag t) :
    3/10*(t.sqrt:ℝ) < diagonal t-negDiag t := by
  have sq := Real.sq_sqrt (Nat.cast_nonneg t.sqrt)
  have floor : (10^14:ℝ) ≤ (t.sqrt:ℝ) := by exact_mod_cast big
  have root := Real.sqrt_nonneg (t.sqrt:ℝ)
  have lo : 10^7 ≤ Real.sqrt (t.sqrt:ℝ) := by nlinarith
  have p := mul_le_mul_of_nonneg_right lo root
  have q := mul_le_mul_of_nonneg_right dens (Nat.cast_nonneg (α:=ℝ) t.sqrt)
  nlinarith

end SecondTransfer
