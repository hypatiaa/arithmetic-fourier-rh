import Capacity
import Downstream
open Finset Filter
noncomputable section
namespace SecondTransfer
open DivisorPair QuadraticBridge OuterPayment

/-- Apply the proper-divisor identity in one coordinate. -/
def pull (B a : ℕ) (f : ℕ → ℝ) := f a - ∑ n ∈ multiples B a, f n

def compress (B : ℕ) (f : ℕ → ℕ → ℝ) (a b : ℕ) :=
  pull B a (fun n => pull B b (f n))

private theorem linear (B : ℕ) (hB : 2≤B) (f : ℕ → ℝ) :
    (∑ a ∈ I B, mu a*f a) = ∑ a ∈ inner B, mu a * pull B a f := by
  rw [← sum_Ioc_consecutive (fun a => mu a*f a) (Nat.zero_le (B/2)) (Nat.div_le_self B 2)]
  simp only [pull,mul_sub,sum_sub_distrib,linear_transfer hB]
  simp only [sub_neg_eq_add]
  rfl

/-- Works for every signed kernel. Capacity and positivity are separate questions. -/
theorem compress_exact (B : ℕ) (hB : 2≤B) (f : ℕ → ℕ → ℝ) :
    weighted (I B) (I B) f = weighted (inner B) (inner B) (compress B f) := by
  unfold weighted
  simp_rw [linear B hB (f _)]
  rw [linear B hB]
  apply sum_congr rfl
  intro a _
  congr 1
  let z := fun n b => pull B b (f n)
  change (∑ b ∈ inner B,mu b*z a b) - (∑ n ∈ multiples B a, ∑ b ∈ inner B,mu b*z n b) =
    ∑ b ∈ inner B,mu b*(z a b-∑ n ∈ multiples B a,z n b)
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm (s:=multiples B a) (t:=inner B)]

def firstSquares (t : ℕ) := completed t t.sqrt
def secondForm (t : ℕ) := weighted (inner (t.sqrt/2)) (inner (t.sqrt/2))
    (compress (t.sqrt/2) (reducedKernel t t.sqrt))
def restoredForm (t : ℕ) := weighted (inner (t.sqrt/2)) (inner (t.sqrt/2))
    (compress (t.sqrt/2) (compress t.sqrt (fun a b => K (t/(a*b)))))

theorem second_identity {t : ℕ} (ht : 4≤t.sqrt) :
    R t = -firstSquares t - secondForm t - diagonal t := by
  rw [MobiusCapacity.full_inner_identity rfl (by omega : 2≤t.sqrt)]
  change _ = -completed t t.sqrt - _ - _
  unfold secondForm
  rw [← compress_exact (t.sqrt/2) (by omega) (reducedKernel t t.sqrt)]
  rfl

theorem restored_identity {t : ℕ} (ht : 4≤t.sqrt) : Q t = restoredForm t := by
  change rectangle t _ _ mu = _
  have r : rectangle t (I t.sqrt) (I t.sqrt) mu =
      weighted (I t.sqrt) (I t.sqrt) (fun a b => K (t/(a*b))) := by
    simp only [rectangle,weighted,mul_sum,mul_assoc]
  rw [r,compress_exact t.sqrt (by omega)]
  exact compress_exact (t.sqrt/2) (by omega) _

/-- The completed squares may be spent only once. -/
theorem square_budget {t : ℕ} (ht : 4≤t.sqrt) :
    restoredForm t = firstSquares t + secondForm t := by
  have r := full_signed_identity t
  rw [restored_identity ht] at r
  linarith [second_identity ht]

/-- Exact threshold with the square and diagonal allowances retained. -/
theorem sharp_threshold {t : ℕ} (ht : 4≤t.sqrt) (y : ℝ) :
    R t ≤ y ↔ -(y+firstSquares t+diagonal t) ≤ secondForm t := by
  rw [second_identity ht]
  constructor <;> intro h <;> linarith

open HardPair.Downstream

def budgetBound (a : ℝ) : Prop := ∃ C : ℝ, 0≤C ∧ ∀ᶠ t : ℕ in atTop,
    -(C*(t:ℝ)^a+firstSquares t+diagonal t) ≤ secondForm t

theorem upper_iff_budget (a : ℝ) : UpperPower R a ↔ budgetBound a := by
  constructor <;> rintro ⟨C,hC,h⟩ <;> refine ⟨C,hC,?_⟩
  · filter_upwards [h,eventually_ge_atTop 16] with t h ht
    exact (sharp_threshold (Nat.le_sqrt.mpr (by omega)) _).mp h
  · filter_upwards [h,eventually_ge_atTop 16] with t h ht
    exact (sharp_threshold (Nat.le_sqrt.mpr (by omega)) _).mpr h

theorem budget_iff_RH :
    (∀ ε : ℝ, 0<ε → budgetBound (1/2+ε)) ↔ RiemannHypothesis := by
  rw [← upper_remainder_iff_riemannHypothesis]
  exact forall_congr' (fun ε => forall_congr' (fun _ => (upper_iff_budget (1/2+ε)).symm))

end SecondTransfer
