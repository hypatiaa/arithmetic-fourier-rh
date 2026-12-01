import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace QuotientCells

/-- Two occupied residues per complete period of length six. -/
def count (x : ℕ) : ℕ := (x+5)/6 + (x+1)/6

def lower (B : ℕ) := ((B+1)^2-1)/2

def kernel (B t : ℕ) : ℕ := count (B^2/t) - count (lower B/t)

theorem count_eq_card (x : ℕ) :
    count x = ((Icc 1 x).filter fun n => n.Coprime 6).card := by
  induction x with
  | zero => decide
  | succ x ih =>
    have hi : Icc 1 (x+1) = insert (x+1) (Icc 1 x) := by ext n; simp; omega
    have hn : x+1 ∉ Icc 1 x := by simp
    rw [hi, filter_insert]
    by_cases hc : (x+1).Coprime 6
    · rw [ite_eq_left hc, card_insert_of_notMem (show x+1 ∉ (Icc 1 x).filter (fun n => n.Coprime 6) from
          fun h => hn (mem_filter.mp h).1), ← ih]
      change (x+1).gcd 6 = 1 at hc
      rw [Nat.gcd_comm, Nat.gcd_rec] at hc
      unfold count
      have hm := Nat.mod_lt (x+1) (by decide : 0<6)
      interval_cases h : ((x+1)%6) <;> simp_all <;> omega
    · rw [ite_eq_right hc, ← ih]
      change ¬ (x+1).gcd 6 = 1 at hc
      rw [Nat.gcd_comm, Nat.gcd_rec] at hc
      unfold count
      have hm := Nat.mod_lt (x+1) (by decide : 0<6)
      interval_cases h : ((x+1)%6) <;> simp_all <;> omega

theorem isolated_step {B t : ℕ} (hb : 100 ≤ B) (ht : 0 < t) (h : 5*t ≤ 6*B) :
    B^2/(t+2) < B^2/t := by
  have hsq := Nat.mul_self_le_mul_self h
  have hB := Nat.mul_le_mul_right B (show 6 ≤ B by omega)
  have hs : t*t+2*t ≤ 2*(B^2) := by nlinarith
  have upper := Nat.div_add_mod (B^2) t
  have hm := Nat.mod_lt (B^2) ht
  have hq : t ≤ 2*(B^2/t) := by
    by_contra! bad
    have := Nat.mul_le_mul_right t bad.le
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<t+2)).2
  nlinarith

/-- A class touching the short window contains at most one odd product. -/
theorem isolate_odd_product {B t z : ℕ} (hb : 100 ≤ B) (ht : Odd t) (hz : Odd z)
    (hw : 5*t ≤ 6*B) (heq : B^2/t = B^2/z) : t = z := by
  obtain ⟨k,rfl⟩ := ht
  obtain ⟨j,rfl⟩ := hz
  rcases lt_trichotomy k j with h | h | h
  · have gap := isolated_step hb (by omega : 0 < 2*k+1) hw
    have v := Nat.div_le_div_left (a:=B^2) (show 2*k+1+2 ≤ 2*j+1 by omega) (by omega)
    omega
  · subst j; rfl
  · have gap := isolated_step hb (by omega : 0 < 2*j+1) (show 5*(2*j+1) ≤ 6*B by omega)
    have v := Nat.div_le_div_left (a:=B^2) (show 2*j+1+2 ≤ 2*k+1 by omega) (by omega)
    omega

theorem kernel_lower {B t : ℕ} (hb : 100 ≤ B) (ht : 0 < t) (hw : 5*t ≤ 6*B) :
    B ≤ 10 * kernel B t := by
  let u := B^2 / t
  let v := lower B / t
  have hu : B^2 < (u+1)*t := (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_self _)
  have hv : v*t ≤ lower B := Nat.div_mul_le_self _ _
  have hl : 2*lower B ≤ B^2 + 2*B := by
    unfold lower
    have he : (B+1)^2 = (B^2+2*B)+1 := by ring
    rw [he]; omega
  have hg : 5*B+90 ≤ 15*u-15*v := by
    by_contra! hn
    have bad : 15*u < 15*v+5*B+90 := by omega
    have hh := Nat.mul_le_mul_right t bad.le
    have hz := Nat.mul_le_mul_left (5*B+105) hw
    have hB := Nat.mul_le_mul_right B hb
    nlinarith
  change B ≤ 10*(count u - count v)
  unfold count
  omega

end QuotientCells
