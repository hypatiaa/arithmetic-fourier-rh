import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace LargePairBoundary

variable {ι : Type*}

/-- The cut at `T` separates the two products with a common cofactor `m`. -/
def Crosses (T a b m : ℕ) : Prop :=
  a * m ≤ T ∧ T < b * m

/-- The paired half-open label intervals `[a i, b i)` are disjoint. -/
def DisjointLabels (s : Finset ι) (a b : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ a j ∨ b j ≤ a i

theorem crosses_iff_label_cut {T a b m : ℕ} (hm : 0 < m) :
    Crosses T a b m ↔ a ≤ T / m ∧ T / m < b := by
  unfold Crosses
  rw [Nat.le_div_iff_mul_le hm, Nat.div_lt_iff_lt_mul hm]

theorem crossing_unique {s : Finset ι} {a b : ι → ℕ} (h : DisjointLabels s a b)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {T m : ℕ}
    (hci : Crosses T (a i) (b i) m) (hcj : Crosses T (a j) (b j) m) : i = j := by
  by_contra hne
  rcases h i hi j hj hne with hij | hji
  · exact (not_lt_of_ge ((Nat.mul_le_mul_right m hij).trans hcj.1)) hci.2
  · exact (not_lt_of_ge ((Nat.mul_le_mul_right m hji).trans hci.1)) hcj.2

/-- Endpoint events in a finite pool of labels and cofactors, excluding cofactor zero. -/
noncomputable def events (s : Finset ι) (r : Finset ℕ) (a b : ι → ℕ) (T : ℕ) :
    Finset (ι × ℕ) := by
  classical
  exact (s ×ˢ r).filter fun x => 0 < x.2 ∧ Crosses T (a x.1) (b x.1) x.2

@[simp] theorem mem_events {s : Finset ι} {r : Finset ℕ} {a b : ι → ℕ} {T : ℕ}
    {x : ι × ℕ} : x ∈ events s r a b T ↔
      x.1 ∈ s ∧ x.2 ∈ r ∧ 0 < x.2 ∧ Crosses T (a x.1) (b x.1) x.2 := by
  classical
  simp [events, and_assoc]

theorem events_card_le {s : Finset ι} {r : Finset ℕ} {a b : ι → ℕ} {A : ℕ}
    (hA : 0 < A) (ha : ∀ i ∈ s, A ≤ a i) (hd : DisjointLabels s a b) (T : ℕ) :
    #(events s r a b T) ≤ T / A := by
  classical
  calc
    #(events s r a b T) ≤ #(Icc 1 (T / A)) := by
      apply card_le_card_of_injOn Prod.snd
      · intro x hx
        obtain ⟨hi, _, hm, hcross⟩ := mem_events.mp hx
        apply mem_Icc.mpr
        refine ⟨hm, (Nat.le_div_iff_mul_le hA).2 ?_⟩
        rw [Nat.mul_comm x.2 A]
        exact (Nat.mul_le_mul_right x.2 (ha x.1 hi)).trans hcross.1
      · rintro ⟨i, m⟩ hi ⟨j, n⟩ hj (rfl : m = n)
        obtain ⟨his, _, _, hci⟩ := mem_events.mp hi
        obtain ⟨hjs, _, _, hcj⟩ := mem_events.mp hj
        exact congrArg (fun k => (k, m)) (crossing_unique hd his hjs hci hcj)
    _ = T / A := by simp [Nat.card_Icc]

/-- A product lies in the same upper dyadic band as in the integer pairing scan. -/
def InBand (X a m : ℕ) : Prop :=
  X / 2 < a * m ∧ a * m ≤ X

theorem single_member_crosses {X a b m : ℕ} (hab : a ≤ b)
    (h : (InBand X a m ∧ ¬ InBand X b m) ∨ (InBand X b m ∧ ¬ InBand X a m)) :
    Crosses X a b m ∨ Crosses (X / 2) a b m := by
  have hmul := Nat.mul_le_mul_right m hab
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact Or.inl ⟨ha.2, lt_of_not_ge fun hu => hb ⟨ha.1.trans_le hmul, hu⟩⟩
  · exact Or.inr ⟨le_of_not_gt fun hl => ha ⟨hl, hmul.trans hb.2⟩, hb.1⟩

/-- Cofactors for which exactly one of the two paired labels survives the band clipping. -/
noncomputable def clipped (s : Finset ι) (r : Finset ℕ) (a b : ι → ℕ) (X : ℕ) :
    Finset (ι × ℕ) := by
  classical
  exact (s ×ˢ r).filter fun x => 0 < x.2 ∧
    ((InBand X (a x.1) x.2 ∧ ¬ InBand X (b x.1) x.2) ∨
      (InBand X (b x.1) x.2 ∧ ¬ InBand X (a x.1) x.2))

/-- The upper and lower cuts each admit at most one crossing per cofactor. -/
theorem clipped_card_le {s : Finset ι} {r : Finset ℕ} {a b : ι → ℕ} {A : ℕ}
    (hA : 0 < A) (ha : ∀ i ∈ s, A ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i)
    (hd : DisjointLabels s a b) (X : ℕ) :
    #(clipped s r a b X) ≤ X / A + (X / 2) / A := by
  classical
  have hsub : clipped s r a b X ⊆ events s r a b X ∪ events s r a b (X / 2) := by
    intro x hx
    have hmem := (mem_filter.mp hx)
    obtain ⟨hi, hm⟩ := mem_product.mp hmem.1
    rcases single_member_crosses (hab x.1 hi) hmem.2.2 with h | h
    · exact mem_union.mpr (Or.inl (mem_events.mpr ⟨hi, hm, hmem.2.1, h⟩))
    · exact mem_union.mpr (Or.inr (mem_events.mpr ⟨hi, hm, hmem.2.1, h⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (events_card_le hA ha hd X) (events_card_le hA ha hd (X / 2))))

end LargePairBoundary
