import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! An elementary uniform lower bound for the weight of central reduced Farey anchors. -/

open Finset

namespace MobiusBand

def fareyBand (N : ℕ) : Finset ℕ := Ioc (N / 8) (N / 4)

def centralReduced (q : ℕ) : Finset ℕ :=
  (Icc 1 q).filter (fun a ↦ a.Coprime q ∧ q ≤ 4*a ∧ 4*a ≤ 3*q)

private theorem inv_sq_sum_aux (m : ℕ) (hm : 2 ≤ m) :
    (∑ k ∈ Icc 2 m, (1 : ℝ) / (k : ℝ)^2) ≤ 3/4 - 1/(m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have h₁ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h₂ : 0 < (m : ℝ) + 1 := by positivity
    have hstep : 1 / ((m : ℝ) + 1)^2 ≤ 1/(m : ℝ) - 1/((m : ℝ)+1) := by
      field_simp
      nlinarith
    linarith

private theorem inv_sq_sum_le (m : ℕ) :
    (∑ k ∈ Icc 2 m, (1 : ℝ) / (k : ℝ)^2) ≤ 3/4 := by
  by_cases hm : 2 ≤ m
  · exact (inv_sq_sum_aux m hm).trans (sub_le_self _ (by positivity))
  · rw [Icc_eq_empty_of_lt (Nat.lt_of_not_ge hm), sum_empty]
    norm_num

private def square (m : ℕ) : Finset (ℕ × ℕ) := (Icc 1 m) ×ˢ (Icc 1 m)

private def primitive (m : ℕ) : Finset (ℕ × ℕ) :=
  (square m).filter (fun p ↦ p.1.Coprime p.2)

private def orderedPrimitive (m : ℕ) : Finset (ℕ × ℕ) :=
  (primitive m).filter (fun p ↦ p.1 < p.2)

private def multiples (m k : ℕ) : Finset (ℕ × ℕ) :=
  (square (m / k)).image (fun p ↦ (k * p.1, k * p.2))

private theorem square_card (m : ℕ) : (square m).card = m * m := by simp [square]

private theorem nonprimitive_card_le (m : ℕ) :
    (((square m).filter (fun p ↦ ¬p.1.Coprime p.2)).card : ℝ) ≤ 3/4 * (m : ℝ)^2 := by
  let bad := (square m).filter (fun p ↦ ¬p.1.Coprime p.2)
  have hcover : bad ⊆ (Icc 2 m).biUnion (multiples m) := by
    intro p hp
    obtain ⟨hpm, hpc⟩ := mem_filter.mp hp
    obtain ⟨⟨hx₁, hxm⟩, ⟨hy₁, hym⟩⟩ :=
      (show (1 ≤ p.1 ∧ p.1 ≤ m) ∧ (1 ≤ p.2 ∧ p.2 ≤ m) by simpa [square] using hpm)
    let d := p.1.gcd p.2
    have hdx : d ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
    have hdy : d ∣ p.2 := Nat.gcd_dvd_right p.1 p.2
    have hd : 0 < d := Nat.gcd_pos_of_pos_left p.2 (by omega)
    have hd₁ : 2 ≤ d := by
      have hne : d ≠ 1 := hpc
      omega
    have hxdiv : d * (p.1 / d) = p.1 := Nat.mul_div_cancel' hdx
    have hydiv : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' hdy
    have hxdivpos : 1 ≤ p.1 / d := Nat.div_pos (Nat.le_of_dvd hx₁ hdx) hd
    have hydivpos : 1 ≤ p.2 / d := Nat.div_pos (Nat.le_of_dvd hy₁ hdy) hd
    refine mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨hd₁, (Nat.le_of_dvd (by omega : 0 < p.1) hdx).trans hxm⟩, ?_⟩
    refine mem_image.mpr ⟨(p.1 / d, p.2 / d), ?_, Prod.ext hxdiv hydiv⟩
    simp only [square, mem_product, mem_Icc]
    exact ⟨⟨hxdivpos, Nat.div_le_div_right hxm⟩, ⟨hydivpos, Nat.div_le_div_right hym⟩⟩
  have hcards : bad.card ≤ ∑ k ∈ Icc 2 m, (m/k)*(m/k) := by
    refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
    exact sum_le_sum (fun k _ ↦ card_image_le.trans_eq (square_card (m/k)))
  have hcast : (bad.card : ℝ) ≤ ∑ k ∈ Icc 2 m, ((m/k : ℕ) : ℝ)^2 := by
    exact_mod_cast (by simpa [pow_two] using hcards)
  calc
    (bad.card : ℝ) ≤ ∑ k ∈ Icc 2 m, ((m/k : ℕ) : ℝ)^2 := hcast
    _ ≤ ∑ k ∈ Icc 2 m, (m : ℝ)^2 * (1 / (k : ℝ)^2) := by
      apply sum_le_sum
      intro k hk
      have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from lt_of_lt_of_le (by decide) (mem_Icc.mp hk).1)
      have hle : ((m/k : ℕ) : ℝ) ≤ (m : ℝ) / k := by
        apply (le_div_iff₀ hk').mpr
        exact_mod_cast Nat.div_mul_le_self m k
      calc
        _ ≤ ((m : ℝ) / k)^2 := pow_le_pow_left₀ (by positivity) hle 2
        _ = _ := by rw [div_pow]; ring
    _ ≤ _ := by
      rw [← mul_sum, mul_comm (3/4)]
      exact mul_le_mul_of_nonneg_left (inv_sq_sum_le m) (sq_nonneg _)

private theorem ordered_primitive_lb (m : ℕ) (hm : 4 ≤ m) :
    (m : ℝ)^2/16 ≤ ((orderedPrimitive m).card : ℝ) := by
  let t := orderedPrimitive m
  have hcover : primitive m ⊆ insert (1,1) (t ∪ t.image Prod.swap) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy, hcop⟩ := mem_filter.mp hp
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hp, hlt⟩))
    · subst y
      have hx : x = 1 := by simpa using hcop
      simp [hx]
    · refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(y,x), ?_, rfl⟩))
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨?_, hcop.symm⟩, hgt⟩
      simpa only [square, mem_product, and_comm] using hxy
  have hcard : (primitive m).card ≤ 2*t.card + 1 := by
    have h := (card_le_card hcover).trans (card_insert_le _ _)
    have hu := card_union_le t (t.image Prod.swap)
    have hi : (t.image Prod.swap).card ≤ t.card := card_image_le
    omega
  have hcardR : ((primitive m).card : ℝ) ≤ 2*(t.card : ℝ)+1 := by exact_mod_cast hcard
  have hpop := card_filter_add_card_filter_not (s := square m) (fun p ↦ p.1.Coprime p.2)
  rw [square_card] at hpop
  have hpopR : (m : ℝ)^2 = ((primitive m).card : ℝ) +
      (((square m).filter (fun p ↦ ¬p.1.Coprime p.2)).card : ℝ) := by
    exact_mod_cast (show m^2 = _ from by simpa [pow_two, primitive] using hpop.symm)
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  change (m : ℝ)^2/16 ≤ (t.card : ℝ)
  nlinarith [nonprimitive_card_le m, sq_nonneg ((m : ℝ)-4)]

private def liftNumerator (N : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 + (N/8/(2*p.2)+1)*p.2

private def liftAnchor (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (2*liftNumerator N p+p.2, liftNumerator N p)

private def anchors (N : ℕ) : Finset (ℕ × ℕ) :=
  (fareyBand N).biUnion (fun q ↦ (centralReduced q).image (fun a ↦ (q,a)))

private theorem anchors_card (N : ℕ) :
    (anchors N).card = ∑ q ∈ fareyBand N, (centralReduced q).card := by
  rw [anchors, card_biUnion]
  · exact sum_congr rfl (fun q _ ↦ card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h))
  · intro q _ r _ hqr
    apply disjoint_left.mpr
    intro p hpq hpr
    obtain ⟨a, _, haq⟩ := mem_image.mp hpq
    obtain ⟨b, _, hbr⟩ := mem_image.mp hpr
    exact hqr (congrArg Prod.fst (haq.trans hbr.symm))

private theorem lift_mem {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ orderedPrimitive (N/48)) :
    liftAnchor N p ∈ anchors N := by
  obtain ⟨hprim, hxy⟩ := mem_filter.mp hp
  obtain ⟨hbox,hcop⟩ := mem_filter.mp hprim
  obtain ⟨⟨hx,hxm⟩,⟨hy,hym⟩⟩ :=
    (show (1 ≤ p.1 ∧ p.1 ≤ N/48) ∧ (1 ≤ p.2 ∧ p.2 ≤ N/48) by simpa [square] using hbox)
  let a := liftNumerator N p
  let q := 2*a+p.2
  let k := N/8/(2*p.2)
  have hstep : (k+1)*(2*p.2) = k*(2*p.2)+2*p.2 := by ring
  have hlow : N/8 < k*(2*p.2)+2*p.2 := by
    have heq := Nat.div_add_mod (N/8) (2*p.2)
    have hlt := Nat.mod_lt (N/8) (by omega : 0 < 2*p.2)
    calc
      _ = (2*p.2)*k + N/8%(2*p.2) := heq.symm
      _ < (2*p.2)*k + 2*p.2 := Nat.add_lt_add_left hlt _
      _ = _ := by rw [Nat.mul_comm (2*p.2) k]
  have hhigh : k*(2*p.2) ≤ N/8 := Nat.div_mul_le_self _ _
  have hq : q = (k+1)*(2*p.2)+(2*p.1+p.2) := by dsimp [q,a,k,liftNumerator]; ring
  have hya : p.2 ≤ a := by
    change p.2 ≤ p.1 + (k+1)*p.2
    rw [Nat.add_mul, one_mul]
    omega
  have hqa : q ∈ fareyBand N := by
    change q ∈ Ioc (N/8) (N/4)
    rw [mem_Ioc, hq, hstep]
    omega
  have hca : a.Coprime p.2 := (Nat.coprime_add_mul_right_left _ _ _).mpr hcop
  have hcq : a.Coprime q := (Nat.coprime_mul_right_add_right _ _ _).mpr hca
  refine mem_biUnion.mpr ⟨q,hqa, mem_image.mpr ⟨a, ?_, rfl⟩⟩
  simp only [centralReduced, mem_filter, mem_Icc]
  exact ⟨⟨by omega, by dsimp [q]; omega⟩, hcq, by dsimp [q]; omega, by dsimp [q]; omega⟩

private theorem lift_inj (N : ℕ) :
    Set.InjOn (liftAnchor N) (↑(orderedPrimitive (N/48)) : Set (ℕ × ℕ)) := by
  intro p hp r hr he
  have hp' := (mem_filter.mp (show p ∈ orderedPrimitive (N/48) from hp)).2
  have hr' := (mem_filter.mp (show r ∈ orderedPrimitive (N/48) from hr)).2
  have ha : liftNumerator N p = liftNumerator N r := congrArg Prod.snd he
  have hq : 2*liftNumerator N p+p.2 = 2*liftNumerator N r+r.2 := congrArg Prod.fst he
  have hy : p.2 = r.2 := by omega
  have hm (u : ℕ × ℕ) (hu : u.1 < u.2) : liftNumerator N u % u.2 = u.1 := by
    simp [liftNumerator, Nat.mod_eq_of_lt hu]
  exact Prod.ext (calc
    p.1 = liftNumerator N p % p.2 := (hm p hp').symm
    _ = liftNumerator N r % r.2 := by rw [ha,hy]
    _ = r.1 := hm r hr') hy

/-- The central reduced anchors carry a positive linear amount of total weight. -/
theorem eventually_farey_anchor_mass :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) ≤ ∑ q ∈ fareyBand N, (centralReduced q).card / (q : ℝ) := by
  refine ⟨1/147456, by positivity, 192, fun N hN ↦ ?_⟩
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcast1 : (N : ℝ) / 96 ≤ ((N/48 : ℕ) : ℝ) := by
    have hnat : N ≤ 96*(N/48) := by omega
    have hr : (N : ℝ) ≤ 96*((N/48 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hb := (ordered_primitive_lb (N/48) (by omega)).trans
    (show ((orderedPrimitive (N/48)).card : ℝ) ≤ (anchors N).card from by
      exact_mod_cast card_le_card_of_injOn (liftAnchor N) (fun _ hp ↦ lift_mem hp) (lift_inj N))
  calc
    (1/147456 : ℝ)*(N : ℝ) = ((N : ℝ)/96)^2 / 16 / (N : ℝ) := by
      field_simp
      ring
    _ ≤ ((anchors N).card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right
        ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcast1 2) (by norm_num)).trans hb)
        hN₀.le
    _ = ∑ q ∈ fareyBand N, (centralReduced q).card / (N : ℝ) := by
      rw [anchors_card, Nat.cast_sum, sum_div]
    _ ≤ _ := by
      apply sum_le_sum
      intro q hq
      have ⟨hq₁,hq₂⟩ := mem_Ioc.mp hq
      exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < q by omega))
        (by exact_mod_cast (show q ≤ N by omega))

end MobiusBand
