import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

open Finset

namespace FareyGramObstruction

def I₁ (N : ℕ) : Finset ℕ := Ioc (N / 2) N
def I₂ (N : ℕ) : Finset ℕ := Ioc (N / 3) (N / 2)

def S₁ (N : ℕ) : Finset ℕ := (I₁ N).filter Squarefree
def S₂ (N : ℕ) : Finset ℕ := (I₂ N).filter Squarefree

def s₁ (N : ℕ) : ℕ := (S₁ N).card
def s₂ (N : ℕ) : ℕ := (S₂ N).card

theorem mem_I₁_iff (N d : ℕ) : d ∈ I₁ N ↔ N / d = 1 := by
  by_cases hd : d = 0
  · simp [I₁, hd]
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  rw [I₁, Finset.mem_Ioc, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  have hlo : 1 ≤ N / d ↔ 1 * d ≤ N := Nat.le_div_iff_mul_le hd'
  have hhi : N / d < 2 ↔ N < 2 * d := Nat.div_lt_iff_lt_mul hd'
  omega

theorem mem_I₂_iff (N d : ℕ) : d ∈ I₂ N ↔ N / d = 2 := by
  by_cases hd : d = 0
  · simp [I₂, hd]
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  rw [I₂, Finset.mem_Ioc, Nat.div_lt_iff_lt_mul (by decide : 0 < 3),
    Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have hlo : 2 ≤ N / d ↔ 2 * d ≤ N := Nat.le_div_iff_mul_le hd'
  have hhi : N / d < 3 ↔ N < 3 * d := Nat.div_lt_iff_lt_mul hd'
  omega

private def multiples (l h k : ℕ) : Finset ℕ := (Ioc l h).filter (fun d ↦ k ∣ d)

private theorem multiples_card (l h k : ℕ) (hlh : l ≤ h) :
    (multiples l h k).card = h / k - l / k := by
  have hd : Disjoint (multiples 0 l k) (multiples l h k) := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    simp only [multiples, Finset.mem_filter, Finset.mem_Ioc] at hd hd'
    omega
  have hu : multiples 0 l k ∪ multiples l h k = multiples 0 h k := by
    ext d
    simp only [multiples, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    omega
  have he := Finset.card_union_of_disjoint hd
  rw [hu] at he
  unfold multiples at he ⊢
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at he
  omega

private theorem div_real_bounds (n k : ℕ) (hk : 0 < k) :
    (n / k : ℕ) ≤ (n : ℝ) / k ∧ (n : ℝ) / k ≤ (n / k : ℕ) + 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · apply (le_div_iff₀ hk').mpr
    exact_mod_cast Nat.div_mul_le_self n k
  · apply (div_le_iff₀ hk').mpr
    have hn : n < (n / k + 1) * k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    exact_mod_cast hn.le

private theorem multiples_bounds (l h k : ℕ) (hlh : l ≤ h) (hk : 0 < k) :
    ((h : ℝ) - l) / k - 1 ≤ (multiples l h k).card ∧
      ((multiples l h k).card : ℝ) ≤ ((h : ℝ) - l) / k + 1 := by
  rw [multiples_card l h k hlh, Nat.cast_sub (Nat.div_le_div_right hlh)]
  have hl := div_real_bounds l k hk
  have hh := div_real_bounds h k hk
  rw [sub_div]
  constructor <;> linarith [hl.1, hl.2, hh.1, hh.2]

private def oddSquare (j : ℕ) : ℕ := (2 * (j + 2) + 1)^2

private theorem oddSquare_pos (j : ℕ) : 0 < oddSquare j := by unfold oddSquare; positivity

private theorem oddSquare_recip_le (j : ℕ) :
    (1 : ℝ) / (oddSquare j : ℝ) ≤
      1 / (4 * ((j : ℝ) + 2)) - 1 / (4 * ((j : ℝ) + 3)) := by
  have hj : (0 : ℝ) ≤ j := by positivity
  have h1 : 0 < 4 * ((j : ℝ) + 2) := by positivity
  have h2 : 0 < 4 * ((j : ℝ) + 3) := by positivity
  unfold oddSquare
  push_cast
  rw [div_sub_div _ _ h1.ne' h2.ne']
  rw [show 1 * (4 * ((j : ℝ) + 3)) - (4 * ((j : ℝ) + 2)) * 1 = 4 by ring]
  apply (div_le_div_iff₀ (by positivity) (mul_pos h1 h2)).mpr
  nlinarith

private theorem oddSquare_recip_sum (m : ℕ) :
    (∑ j ∈ range m, (1 : ℝ) / (oddSquare j : ℝ)) ≤ 1/8 := by
  have htel (m : ℕ) :
      (∑ j ∈ range m, ((1 : ℝ) / (4 * ((j : ℝ) + 2)) -
        1 / (4 * ((j : ℝ) + 3)))) = 1 / 8 - 1 / (4 * ((m : ℝ) + 2)) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      rw [show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring]
      ring
  refine (Finset.sum_le_sum (fun j _ ↦ oddSquare_recip_le j)).trans ?_
  rw [htel]
  exact sub_le_self _ (by positivity)

/-- The elementary squarefree lower bound on an arbitrary positive integer
interval. Excluding squares of 2 and 3, then all odd squares at least 25,
costs at most 35/72 times its length plus rounding. -/
theorem squarefree_interval_lower (l h : ℕ) (hlh : l ≤ h) :
    (37/72 : ℝ) * ((h : ℝ) - l) - ((Nat.sqrt h : ℝ) + 2) ≤
      (((Ioc l h).filter Squarefree).card : ℝ) := by
  let good := (Ioc l h).filter Squarefree
  let bad := (Ioc l h).filter (fun d ↦ ¬Squarefree d)
  let high := (range (Nat.sqrt h)).biUnion (fun j ↦ multiples l h (oddSquare j))
  have hcover : bad ⊆ multiples l h 4 ∪ multiples l h 9 ∪ high := by
    intro d hd
    obtain ⟨hdmem, hbad⟩ := Finset.mem_filter.mp hd
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p, hprime, hdiv⟩ := hbad
    by_cases hp2 : p = 2
    · subst p
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdmem, hdiv⟩))
    by_cases hp3 : p = 3
    · subst p
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdmem, hdiv⟩))
    have hpodd := hprime.eq_two_or_odd.resolve_left hp2
    let k := p / 2
    have hk : p = 2 * k + 1 := by dsimp [k]; omega
    have hp5 : 5 ≤ p := by have := hprime.two_le; omega
    have hpd : p ≤ Nat.sqrt h := Nat.le_sqrt.mpr
      ((Nat.le_of_dvd (by have := (Finset.mem_Ioc.mp hdmem).1; omega) hdiv).trans
        (Finset.mem_Ioc.mp hdmem).2)
    have hidx : k - 2 ∈ range (Nat.sqrt h) := by rw [mem_range]; omega
    apply Finset.mem_union_right _
    apply Finset.mem_biUnion.mpr
    refine ⟨k - 2, hidx, Finset.mem_filter.mpr ⟨hdmem, ?_⟩⟩
    have hsq : oddSquare (k-2) = p * p := by
      unfold oddSquare
      rw [pow_two, show 2 * (k - 2 + 2) + 1 = p by omega]
    rwa [hsq]
  have hcard : bad.card ≤
      (multiples l h 4).card + (multiples l h 9).card +
        ∑ j ∈ range (Nat.sqrt h), (multiples l h (oddSquare j)).card := by
    refine (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans ?_)
    exact Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
  have hd : (0 : ℝ) ≤ (h : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast hlh)
  have hsum : (∑ j ∈ range (Nat.sqrt h), ((multiples l h (oddSquare j)).card : ℝ)) ≤
      ((h : ℝ) - l) * (1/8) + Nat.sqrt h := by
    calc
      _ ≤ ∑ j ∈ range (Nat.sqrt h), (((h : ℝ) - l) * (1 / (oddSquare j : ℝ)) + 1) :=
        Finset.sum_le_sum (fun j _ ↦ by
          rw [mul_one_div]
          exact (multiples_bounds l h (oddSquare j) hlh (oddSquare_pos j)).2)
      _ = ((h : ℝ) - l) * (∑ j ∈ range (Nat.sqrt h), (1 / (oddSquare j : ℝ))) + Nat.sqrt h := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (oddSquare_recip_sum _) hd) _
  have hb : ((bad.card : ℕ) : ℝ) ≤ ((h : ℝ) - l) * (35/72) + ((Nat.sqrt h : ℝ) + 2) := by
    have hc : (bad.card : ℝ) ≤ ((multiples l h 4).card : ℝ) +
        ((multiples l h 9).card : ℝ) +
          ∑ j ∈ range (Nat.sqrt h), ((multiples l h (oddSquare j)).card : ℝ) := by exact_mod_cast hcard
    linarith [(multiples_bounds l h 4 hlh (by decide)).2,
      (multiples_bounds l h 9 hlh (by decide)).2]
  have hg : (good.card : ℝ) + bad.card = (h : ℝ) - l := by
    have he : good.card + bad.card = h - l := by
      unfold good bad
      rw [Finset.card_filter_add_card_filter_not, Nat.card_Ioc]
    exact_mod_cast (show (good.card : ℝ) + bad.card = ((h-l : ℕ) : ℝ) by exact_mod_cast he)
  change _ ≤ (good.card : ℝ)
  linarith

private theorem squarefree_interval_upper (l h : ℕ) (hlh : l ≤ h) :
    (((Ioc l h).filter Squarefree).card : ℝ) ≤
      (3/4 : ℝ) * ((h : ℝ) - l) + 1 := by
  let good := (Ioc l h).filter Squarefree
  have he : good ⊆ (Ioc l h).filter (fun n ↦ ¬ 4 ∣ n) := by
    intro n hn
    obtain ⟨hn, hs⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn, Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)⟩
  have hc : (good.card : ℝ) ≤ (((Ioc l h).filter (fun n ↦ ¬ 4 ∣ n)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card he
  have hs : (((Ioc l h).filter (fun n ↦ ¬4 ∣ n)).card : ℝ) + (multiples l h 4).card =
      (h : ℝ) - l := by
    have he' : (multiples l h 4).card + ((Ioc l h).filter (fun n ↦ ¬4 ∣ n)).card = h-l := by
      unfold multiples
      rw [Finset.card_filter_add_card_filter_not, Nat.card_Ioc]
    rw [← Nat.cast_sub hlh]
    exact_mod_cast (by omega : ((Ioc l h).filter (fun n ↦ ¬4 ∣ n)).card + (multiples l h 4).card = h-l)
  change (good.card : ℝ) ≤ _
  linarith [(multiples_bounds l h 4 hlh (by decide)).1]

/-- Explicit eventual size and slack for the two squarefree quotient blocks. -/
theorem squarefree_blocks_eventually :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 * s₂ N + 1 ≤ s₁ N ∧ (N : ℝ) / 20 ≤ s₂ N := by
  refine ⟨1000000, fun N hN ↦ ?_⟩
  have hn : (1000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hdiv2 := div_real_bounds N 2 (by decide)
  have hdiv3 := div_real_bounds N 3 (by decide)
  have hlh : N/3 ≤ N/2 := by omega
  have hn2 : N/2 ≤ N := by omega
  have ha := squarefree_interval_lower (N/2) N hn2
  have hb := squarefree_interval_lower (N/3) (N/2) hlh
  have hc := squarefree_interval_upper (N/3) (N/2) hlh
  have hd : ((Nat.sqrt N : ℕ) : ℝ)^2 ≤ N := by
    exact_mod_cast (Nat.le_sqrt'.mp (le_refl (Nat.sqrt N)))
  have hh : (Nat.sqrt N : ℝ) ≤ (N : ℝ)/500 := by
    nlinarith [sq_nonneg ((Nat.sqrt N : ℝ) - 500)]
  have hh' : (Nat.sqrt (N/2) : ℝ) ≤ (N : ℝ)/500 :=
    (show (Nat.sqrt (N/2) : ℝ) ≤ Nat.sqrt N by exact_mod_cast Nat.sqrt_le_sqrt hn2).trans hh
  change _ ≤ (s₁ N : ℝ) at ha
  change _ ≤ (s₂ N : ℝ) at hb
  change (s₂ N : ℝ) ≤ _ at hc
  constructor
  · exact_mod_cast (show (2 : ℝ) * s₂ N + 1 ≤ s₁ N by
      linarith [hdiv2.1, hdiv2.2, hdiv3.1, hdiv3.2])
  · linarith [hdiv2.1, hdiv2.2, hdiv3.1, hdiv3.2]

end FareyGramObstruction
