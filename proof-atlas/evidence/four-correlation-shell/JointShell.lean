import FourRows
import MobiusStrip
import ShellRamp
open Finset Filter
open private SecondTransfer.linear from SecondTransfer
noncomputable section
namespace JointShell
open DivisorPair OuterPayment SecondTransfer QuadraticBridge

def G (t : ℕ) := compress (t.sqrt/2) (compress t.sqrt (fun i j => K (t/(i*j))))
def domain (t : ℕ) := OuterPayment.inner (t.sqrt/2)
def strip (t : ℕ) := MobiusStrip.strip (t.sqrt/4)
def complement (t : ℕ) := domain t \ strip t
def outside (t : ℕ) := weighted (complement t) (complement t) (G t)
def touchRow (t : ℕ) := weighted (strip t) (domain t) (G t)
def block (t : ℕ) := weighted (strip t) (strip t) (G t)

private theorem transpose (B a b : ℕ) (f : ℕ → ℕ → ℝ) :
    compress B f a b = compress B (fun i j => f j i) b a := by
  simp only [compress,pull,sum_sub_distrib]
  rw [sum_comm (s:=multiples B a) (t:=multiples B b)]
  ring

private theorem symcompress {f : ℕ → ℕ → ℝ} (hf : ∀ i j, f i j = f j i) (B a b : ℕ) :
    compress B f a b = compress B f b a := by
  rw [transpose]
  have e : (fun i j => f j i) = f := funext (fun i => funext (fun j => hf j i))
  rw [e]

private theorem symG (t a b : ℕ) : G t a b = G t b a := by
  exact symcompress (symcompress (fun i j => by rw [Nat.mul_comm i j]) t.sqrt) _ a b

private theorem swap (s v : Finset ℕ) (t : ℕ) :
    weighted s v (G t) = weighted v s (G t) := by
  unfold weighted
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun b _ => sum_congr rfl (fun a _ => by rw [symG t a b]; ring))

private theorem left_split (s v w : Finset ℕ) (f : ℕ → ℕ → ℝ) (hs : s ⊆ v) :
    weighted v w f = weighted s w f + weighted (v \ s) w f := by
  unfold weighted
  rw [add_comm, sum_sdiff hs]

private theorem subset (t : ℕ) : strip t ⊆ domain t := by
  intro a ha
  obtain ⟨hl,hr⟩ := mem_Ioc.mp ha
  apply mem_Ioc.mpr
  unfold MobiusStrip.cut at hl
  exact ⟨by omega, by change a≤t.sqrt/2/2; omega⟩

theorem decompose {t : ℕ} (ht : 4≤t.sqrt) :
    -R t = diagonal t + outside t + 2*touchRow t - block t := by
  have q := restored_identity ht
  change Q t = weighted (domain t) (domain t) (G t) at q
  have p := left_split (strip t) (domain t) (domain t) (G t) (subset t)
  have c := left_split (strip t) (domain t) (complement t) (G t) (subset t)
  have s := left_split (strip t) (domain t) (strip t) (G t) (subset t)
  change weighted (domain t) (domain t) _ = touchRow t + weighted (complement t) (domain t) _ at p
  change weighted (domain t) (complement t) _ = weighted (strip t) (complement t) _ + outside t at c
  change weighted (domain t) (strip t) _ = block t + weighted (complement t) (strip t) _ at s
  rw [swap] at c s
  change touchRow t = block t + weighted (complement t) (strip t) (G t) at s
  linarith [full_signed_identity t,swap (strip t) (complement t) t]

private theorem pull_linear_sum (B a : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ b ∈ s,mu b*pull B a (fun i => f i b)) =
    pull B a (fun i => ∑ b ∈ s,mu b*f i b) := by
  simp only [pull,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm (s:=s) (t:=multiples B a)]

/-- Pull the unrestricted column sum back to its original coordinates. -/
theorem row_contract (B a : ℕ) (hB : 2≤B) (f : ℕ → ℕ → ℝ) :
    (∑ b ∈ inner B, mu b * compress B f a b) =
    pull B a (fun i => ∑ b ∈ I B, mu b * f i b)  := by
  simp_rw [SecondTransfer.linear B hB (f _)]
  exact pull_linear_sum B a _ (fun i b => pull B b (f i))

open FourRows (J)

theorem strip_row {t a : ℕ} (ht : 4≤t.sqrt) (ha : PrimeFibre.core t.sqrt a) :
    (∑ b ∈ domain t, mu b * G t a b) =
    J t.sqrt (t/a) - J t.sqrt (t/(2*a)) - J t.sqrt (t/(3*a)) := by
  unfold G domain
  rw [row_contract _ _ (by omega)]
  simp_rw [show I (t.sqrt/2) = inner t.sqrt from rfl,row_contract _ _ (by omega : 2≤t.sqrt)]
  rw [PrimeFibre.twice_pull ha]
  simp only [FourRows.J,Nat.div_div_eq_div_mul]

/-- A clipped hit weight for an arbitrary window of len consecutive natural cutoffs. -/
def windowHits (lo len n : ℕ) := min len (lo+len-n)

theorem count_window (lo len n : ℕ) :
    #((range len).filter (fun h => n ≤ lo+h)) = windowHits lo len n := by
  have eq : ((range len).filter (fun h => n ≤ lo+h)) = Ico (n-lo) len := by
    ext h; simp only [mem_filter,mem_range,mem_Ico]; omega
  rw [eq,Nat.card_Ico]
  unfold windowHits
  omega

theorem shell_specialization (B n : ℕ) :
    windowHits (B*B) (2*B+1) n = HardPair.ShellRamp.hits B n := by
  unfold windowHits HardPair.ShellRamp.hits
  rw [show (B+1)*(B+1) = B*B+(2*B+1) by ring]

theorem weighted_window (lo len : ℕ) (s : Finset ℕ) (cost : ℕ → ℝ) (threshold : ℕ → ℕ) :
    (∑ h ∈ range len, ∑ i ∈ s, if threshold i ≤ lo+h then cost i else 0) =
    ∑ i ∈ s, (windowHits lo len (threshold i):ℝ)*cost i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,count_window]

end JointShell
