import JointShell
open Finset Filter
noncomputable section
namespace FourJoint
open DivisorPair OuterPayment SecondTransfer JointShell HardPair.Downstream

private theorem lower_coord {t a : ℕ} (ht : 2000≤t.sqrt) (ha : a∈strip t) :
    389*(t.sqrt+1)≤1600*a ∧ PrimeFibre.core t.sqrt a := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
  change 39*(t.sqrt/4)/40<a at hl
  change a≤t.sqrt/4 at hu
  unfold PrimeFibre.core
  omega

theorem flat {t a b : ℕ} (ht : 2000≤t.sqrt) (ha : a∈strip t) (hb : b∈strip t) :
    t/(a*b)=16 := by
  have la := (lower_coord ht ha).1
  have lb := (lower_coord ht hb).1
  have ua := ((lower_coord ht ha).2).1
  have ub := ((lower_coord ht hb).2).1
  have p : 0<a*b := Nat.mul_pos (by omega) (by omega)
  have low := Nat.mul_le_mul ua ub
  have high := Nat.mul_le_mul la lb
  have sq := Nat.sqrt_le t
  have succ := Nat.lt_succ_sqrt t
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul p).mpr
    nlinarith only [high,succ]
  · apply (Nat.le_div_iff_mul_le p).mpr
    nlinarith only [low,sq]

private theorem tail_cap {t a : ℕ} (ht : 2000≤t.sqrt) (ha : a∈strip t) :
    t/a < 5*(t.sqrt+1) := by
  have h := (lower_coord ht ha).1
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mpr
  have p : t.sqrt+1 ≤ 5*a := by omega
  have u := Nat.mul_le_mul_left (t.sqrt+1) p
  nlinarith only [u,Nat.lt_succ_sqrt t]

def corr (t : ℕ) := FourRows.correlation t.sqrt t 1 (strip t) +
  FourRows.correlation t.sqrt t 2 (strip t)/2 + FourRows.correlation t.sqrt t 3 (strip t)/3 +
  FourRows.correlation t.sqrt t 4 (strip t)/4

def harm (t : ℕ) := ∑ a ∈ strip t, mu a * FourRows.harmonicRow (t/a)

theorem exact_row {t : ℕ} (ht : 2000≤t.sqrt) : touchRow t = harm t - corr t := by
  unfold touchRow weighted
  trans ∑ a ∈ strip t, mu a*(FourRows.J t.sqrt (t/a) - FourRows.J t.sqrt (t/a/2) - FourRows.J t.sqrt (t/a/3))
  · apply sum_congr rfl
    intro a ha
    rw [strip_row (by omega) (lower_coord ht ha).2]
    simp only [Nat.div_div_eq_div_mul,Nat.mul_comm a 2,Nat.mul_comm a 3]
  · exact FourRows.sum_four _ _ _ (fun _ ha => tail_cap ht ha)

theorem flat_block {t : ℕ} (ht : 2000≤t.sqrt) :
    block t = PrimeFibre.h*(MobiusStrip.imbalance (t.sqrt/4))^2 := by
  unfold block weighted
  trans ∑ a ∈ strip t, mu a * ∑ b ∈ strip t, mu b * PrimeFibre.h
  · apply sum_congr rfl
    intro a ha
    congr 1
    apply sum_congr rfl
    intro b hb
    rw [show G t a b = PrimeFibre.h from PrimeFibre.restored_entry
      (lower_coord ht ha).2 (lower_coord ht hb).2 (flat ht ha hb)]
  · simp only [MobiusStrip.imbalance,strip,sq,← sum_mul]; ring

/-- The four correlations, the actual complement square, diagonal, and strip-square correction. -/
def joint (t : ℕ) := diagonal t + outside t - 2*corr t -
  PrimeFibre.h*(MobiusStrip.imbalance (t.sqrt/4))^2

theorem joint_identity {t : ℕ} (ht : 2000≤t.sqrt) : joint t + 2*harm t = -R t := by
  have d := decompose (by omega : 4≤t.sqrt)
  rw [exact_row ht, flat_block ht] at d
  unfold joint
  linarith

theorem full_lower : ∃ a C L : ℝ, 0<a ∧ 0≤C ∧ 0≤L ∧ ∀ t : ℕ, 2000≤t.sqrt →
    -(C*t*Real.exp (-a*Real.sqrt (Real.log t)) + L*(t.sqrt:ℝ)) ≤ joint t + 2*harm t := by
  obtain ⟨a,C,L,ha,hC,hL,h⟩ := PrimeOffsets.full_absolute_bound
  exact ⟨a,C,L,ha,hC,hL,fun t ht => by rw [joint_identity ht]; linarith [(abs_le.mp (h t)).2]⟩

end FourJoint
