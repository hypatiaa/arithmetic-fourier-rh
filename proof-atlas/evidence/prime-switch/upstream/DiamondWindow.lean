import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

open Finset ArithmeticFunction
namespace DiamondWindow

/-- A clipped weight is defined on all indices and vanishes above its cap. -/
private theorem sum_multiples (N p : ℕ) (hp : 0 < p) (F : ℕ → ℝ)
    (hF : ∀ n, N < n → F n = 0) :
    ∑ n ∈ (range (N+1)).filter (p ∣ ·), F n =
      ∑ r ∈ range (N+1), F (p*r) := by
  classical
  let s := (range (N+1)).filter (fun r => p*r ≤ N)
  trans ∑ r ∈ s, F (p*r)
  · symm
    apply sum_bij (fun r _ => p*r)
    · intro r hr
      have h := (mem_filter.mp hr).2
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
    · intro r hr u hu h
      exact Nat.eq_of_mul_eq_mul_left hp h
    · intro n hn
      obtain ⟨hn, r, rfl⟩ := mem_filter.mp hn
      have h := mem_range.mp hn
      have hr : r ≤ p*r := by nlinarith
      exact ⟨r, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, rfl⟩
    · intros; rfl
  · apply sum_subset (filter_subset ..)
    intro r hr h
    apply hF
    by_contra! hle
    exact h (mem_filter.mpr ⟨hr, hle⟩)

/-- Remove one prime axis before taking any absolute values. -/
theorem split_prime (N p : ℕ) (hp : p.Prime) (w : ℕ → ℝ)
    (hw : ∀ n, N < n → w n = 0) :
    ∑ n ∈ range (N+1), (moebius n : ℝ)*w n =
      ∑ r ∈ range (N+1), if p ∣ r then 0 else
        (moebius r : ℝ)*(w r - w (p*r)) := by
  classical
  let F := fun n => (moebius n : ℝ)*w n
  change ∑ n ∈ range (N+1), F n = _
  rw [← sum_filter_add_sum_filter_not (range (N+1)) (p ∣ ·) F,
    sum_multiples N p hp.pos F (by intro n hn; simp [F, hw n hn]), sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  by_cases h : p ∣ r
  · have hsq : ¬ Squarefree (p*r) := by
      intro hs
      apply hp.not_isUnit
      exact hs p (by obtain ⟨k,rfl⟩ := h; exact ⟨k, by ring⟩)
    simp [F, h, moebius_eq_zero_of_not_squarefree hsq]
  · have hm := isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr h)
    simp [F, h, hm, moebius_apply_prime hp]
    ring

def difference (w : ℕ → ℝ) (r : ℕ) := w r - w (3*r) - w (5*r) + w (15*r)

/-- Every nonzero Möbius term is accounted for once across the (3,5) diamonds. -/
theorem weighted_diamonds (N : ℕ) (w : ℕ → ℝ) (hw : ∀ n, N < n → w n = 0) :
    ∑ n ∈ range (N+1), (moebius n : ℝ)*w n =
      ∑ r ∈ (range (N+1)).filter (fun r => ¬3 ∣ r ∧ ¬5 ∣ r),
        (moebius r : ℝ)*difference w r := by
  classical
  let v := fun r => if 3 ∣ r then (0:ℝ) else w r - w (3*r)
  have hv : ∀ n, N < n → v n = 0 := by
    intro n hn
    simp [v, hw n hn, hw (3*n) (by omega)]
  rw [split_prime N 3 (by decide) w hw]
  trans ∑ r ∈ range (N+1), (moebius r : ℝ)*v r
  · apply sum_congr rfl
    intro r _
    by_cases h : 3 ∣ r <;> simp [h,v]
  · rw [split_prime N 5 (by decide) v hv, sum_filter]
    apply sum_congr rfl
    intro r _
    have h35 : 3 ∣ 5*r ↔ 3 ∣ r := by omega
    by_cases h3 : 3 ∣ r <;> by_cases h5 : 5 ∣ r <;>
      simp [h3, h5, h35, v, difference, ← Nat.mul_assoc]
    ring_nf
    simp

/-- The root is unique even before any numerical weights are assigned. -/
theorem unique_root {n : ℕ} (hn : Squarefree n) :
    ∃! r : ℕ, (¬3 ∣ r) ∧ (¬5 ∣ r) ∧ (n=r ∨ n=3*r ∨ n=5*r ∨ n=15*r) := by
  have h9 : ¬9 ∣ n := fun h => (by decide : ¬IsUnit (3:ℕ)) (hn 3 h)
  have h25 : ¬25 ∣ n := fun h => (by decide : ¬IsUnit (5:ℕ)) (hn 5 h)
  have exists_root : ∃ r : ℕ, (¬3 ∣ r) ∧ (¬5 ∣ r) ∧
      (n=r ∨ n=3*r ∨ n=5*r ∨ n=15*r) := by
    by_cases h3 : 3 ∣ n <;> by_cases h5 : 5 ∣ n
    · exact ⟨n/15, by omega⟩
    · exact ⟨n/3, by omega⟩
    · exact ⟨n/5, by omega⟩
    · exact ⟨n, by omega⟩
  obtain ⟨r, h⟩ := exists_root
  refine ⟨r, h, ?_⟩
  rintro u ⟨hu3,hu5,hu⟩
  obtain ⟨hr3,hr5,hr⟩ := h
  rcases hr with h|h|h|h <;> rcases hu with k|k|k|k <;> omega

/-- Number of cutoffs t in [lo,lo+len) that include this outer column b. -/
def hits (B lo len a j b : ℕ) : ℝ :=
  if B < b then ((lo+len - max lo (j*a*b) : ℕ) : ℝ) else 0

theorem hits_eq_card (B lo len a j b : ℕ) : hits B lo len a j b =
    (((Ico lo (lo+len)).filter (fun t => B < b ∧ j*a*b ≤ t)).card : ℝ) := by
  classical
  by_cases h : B < b
  · have e : (Ico lo (lo+len)).filter (fun t => B < b ∧ j*a*b ≤ t) =
        Ico (max lo (j*a*b)) (lo+len) := by
      ext t
      simp only [mem_filter, mem_Ico, max_le_iff]
      tauto
    rw [e]
    simp [hits, h]
  · simp [hits, h]

/-- The four clipped correlations, with the actual row signs and 1/j coefficients. -/
theorem four_clipped (B lo len : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    (∑ j ∈ Icc 1 4, ∑ a ∈ s, ((moebius a : ℝ)/j) *
      ∑ b ∈ range (lo+len+1), (moebius b : ℝ)*hits B lo len a j b) =
    ∑ j ∈ Icc 1 4, ∑ a ∈ s, ((moebius a : ℝ)/j) *
      ∑ r ∈ (range (lo+len+1)).filter (fun r => ¬3 ∣ r ∧ ¬5 ∣ r),
        (moebius r : ℝ)*difference (hits B lo len a j) r := by
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro a ha
  congr 1
  apply weighted_diamonds
  intro b hb
  have hja : 1 ≤ j*a := Nat.mul_pos (mem_Icc.mp hj).1 (hs a ha)
  have hprod : b ≤ j*a*b := by simpa using Nat.mul_le_mul_right b hja
  have hmax : lo+len ≤ max lo (j*a*b) := le_trans (by omega : lo+len ≤ j*a*b) (le_max_right ..)
  simp [hits, Nat.sub_eq_zero_of_le hmax]

theorem flat_diamond (w : ℕ → ℝ) (r : ℕ) (h3 : w (3*r) = w r)
    (h5 : w (5*r) = w r) (h15 : w (15*r) = w r) : difference w r = 0 := by
  simp [difference, h3, h5, h15]

/-- Absolute mass of one grouped diamond is bounded by its unsigned vertex mass. -/
theorem abs_difference_le (w : ℕ → ℝ) (r : ℕ) :
    |difference w r| ≤ |w r| + |w (3*r)| + |w (5*r)| + |w (15*r)| := by
  unfold difference
  calc
    _ ≤ |w r - w (3*r) - w (5*r)| + |w (15*r)| := abs_add_le .. 
    _ ≤ (|w r - w (3*r)| + |w (5*r)|) + |w (15*r)| := by
      linarith [abs_sub (w r - w (3*r)) (w (5*r))]
    _ ≤ _ := by linarith [abs_sub (w r) (w (3*r))]

#print axioms weighted_diamonds
#print axioms unique_root
#print axioms hits_eq_card
#print axioms four_clipped
#print axioms flat_diamond
#print axioms abs_difference_le
end DiamondWindow
