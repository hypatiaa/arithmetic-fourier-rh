import OuterPayment
open Finset
open private BandPayment.incidence_le from BandPayment
open private OuterPayment.count OuterPayment.top_gates from OuterPayment
noncomputable section
namespace MobiusCapacity
open DivisorPair QuadraticBridge OuterPayment

private lemma knon (n : ℕ) : 0≤K n := by
  rw [K_eq]
  exact sum_nonneg (fun i _ => by positivity)

theorem scaled_kernel {k c q : ℕ} (h : k*c≤q) : (c:ℝ)*K k ≤ K q := by
  by_cases hc : c=0
  · simpa [hc] using knon q
  have inc : I k ⊆ I q := Ioc_subset_Ioc_right ((Nat.le_mul_of_pos_right k (by omega)).trans h)
  rw [K_eq,K_eq,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro j hj
  have bound : c*(k/j) ≤ q/j := (Nat.le_div_iff_mul_le (mem_Ioc.mp hj).1).mpr (by
    calc
      c*(k/j)*j = c*((k/j)*j) := by ring
      _ ≤ c*k := Nat.mul_le_mul_left c (Nat.div_mul_le_self k j)
      _ ≤ q := (Nat.mul_comm c k).trans_le h)
  rw [← mul_div_assoc]
  gcongr
  exact_mod_cast bound

theorem narrow_capacity {t m a b : ℕ} (ht : 10000*(m*m)≤t)
    (ha : a∈BandPayment.innerBox m) (hb : b∈BandPayment.innerBox m) :
    527*BandPayment.debit m a b ≤ 90*K (t/(a*b)) := by
  have mc := Nat.mul_le_mul (BandPayment.incidence_le ha) (BandPayment.incidence_le hb)
  have fit : 6*(BandPayment.incidence m a*BandPayment.incidence m b) ≤ t/(a*b) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1)).mpr
    nlinarith
  have six : K 6=527/60 := by
    rw [K_eq,show I 6={1,2,3,4,5,6} by decide]
    norm_num
  have l := scaled_kernel fit
  rw [six,Nat.cast_mul] at l
  unfold BandPayment.debit
  linarith

theorem outer_capacity {t B a b : ℕ} (root : t.sqrt=B) (ha : a∈inner B) (hb : b∈inner B) :
    5*charge t B a b ≤ 3*K (t/(a*b)) := by
  have cap : charge t B a b ≤ (multiples B a).card*((multiples B b).card*(3/2:ℝ)) := by
    unfold charge
    convert sum_le_sum (s:=multiples B a) (fun n hn => sum_le_sum (s:=multiples B b)
      (fun m hm => (OuterPayment.top_gates root (mem_filter.mp hn).1 (mem_filter.mp hm).1).2)) using 1
    simp
  have mc := Nat.mul_le_mul (OuterPayment.count ha) (OuterPayment.count hb)
  have sq := Nat.sqrt_le t
  rw [root] at sq
  have fit : 2*((multiples B a).card*(multiples B b).card) ≤ t/(a*b) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1)).mpr
    nlinarith
  have two : K 2=5/2 := by rw [K_eq,show I 2={1,2} by decide]; norm_num
  have l := scaled_kernel fit
  rw [two,Nat.cast_mul] at l
  nlinarith

theorem full_inner_identity {t B : ℕ} (root : t.sqrt=B) (hB : 2≤B) :
    R t = -completed t B - weighted (inner B) (inner B) (reducedKernel t B) - diagonal t := by
  rw [full_signed_identity,full_decomposition root hB,inner_only t B hB]
  ring

end MobiusCapacity
