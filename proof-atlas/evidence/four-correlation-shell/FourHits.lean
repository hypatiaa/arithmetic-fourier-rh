import JointShell

open Finset DivisorPair JointShell
noncomputable section
namespace FourRows

private lemma tail_on_box {B u j a cap : ℕ} (hu : u≤cap) (hj : 0<j) (ha : 0<a) :
    tailMu B (u/a/j) = ∑ b ∈ Ioc B cap, if j*a*b≤u then mu b else 0 := by
  rw [← sum_filter]
  unfold tailMu
  congr 1
  ext b
  have lim : u/a/j≤cap := (Nat.div_le_self ..).trans ((Nat.div_le_self ..).trans hu)
  have e : b≤u/a/j ↔ j*a*b≤u := by
    rw [Nat.le_div_iff_mul_le hj,Nat.le_div_iff_mul_le ha]
    ring_nf
  simp only [mem_filter,mem_Ioc]
  omega

/-- Exact clipped hit weights for the arithmetic correlations, including incomplete shells. -/
theorem window_correlation (B lo len j : ℕ) (s : Finset ℕ) (hj : 0<j)
    (hs : ∀ a∈s, 0<a) :
    (∑ h ∈ range len, correlation B (lo+h) j s) =
    ∑ a ∈ s, ∑ b ∈ Ioc B (lo+len), (windowHits lo len (j*a*b):ℝ)*(mu a*mu b) := by
  unfold correlation
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  trans ∑ h ∈ range len, ∑ b ∈ Ioc B (lo+len),
    if j*a*b≤lo+h then mu a*mu b else 0
  · apply sum_congr rfl
    intro h hh
    have bound : lo+h≤lo+len := Nat.add_le_add_left (mem_range.mp hh).le lo
    rw [tail_on_box bound hj (hs a ha),mul_sum]
    simp [mul_ite]
  · exact weighted_window lo len _ (fun b => mu a*mu b) (fun b => j*a*b)

end FourRows
