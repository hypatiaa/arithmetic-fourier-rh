import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

open ArithmeticFunction Finset

namespace QuotientInterior

/-- The indicator of positive integers coprime to six. -/
def u : ArithmeticFunction ℤ := ⟨fun n => if n.Coprime 6 then 1 else 0, by decide⟩

/-- The Möbius weight restricted to integers coprime to six. -/
def c : ArithmeticFunction ℤ :=
  ⟨fun n => if n.Coprime 6 then moebius n else 0, by decide⟩

/-- The exact count of positive integers through `x` coprime to six. -/
def coprimeCount (x : ℕ) : ℕ := ((Icc 1 x).filter fun k => k.Coprime 6).card

/-- Lower endpoint of the intersection of the upper dyadic bands for `B² ≤ X < (B+1)²`. -/
def interiorLower (B : ℕ) : ℕ := ((B + 1)^2 - 1) / 2

private def truncate (B : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ B then c n else 0, by simp⟩

private theorem truncate_apply (B n : ℕ) : truncate B n = if n ≤ B then c n else 0 := rfl

theorem u_mul_c : u * c = 1 := by
  ext n
  have hrestrict : (u * c) n =
      if n.Coprime 6 then ((zeta : ArithmeticFunction ℤ) * moebius) n else 0 := by
    rw [mul_apply, mul_apply]
    by_cases hn : n.Coprime 6
    · rw [ite_eq_left hn]
      refine sum_congr rfl fun p hp => ?_
      have hc : p.1.Coprime 6 ∧ p.2.Coprime 6 := Nat.coprime_mul_iff_left.mp
        ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ hn : (p.1 * p.2).Coprime 6)
      change (if p.1.Coprime 6 then 1 else 0) * (if p.2.Coprime 6 then moebius p.2 else 0) = _
      rw [ite_eq_left hc.1, ite_eq_left hc.2, natCoe_apply,
        zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp), Nat.cast_one]
    · rw [ite_eq_right hn]
      refine sum_eq_zero fun p hp => ?_
      have hc : ¬ (p.1.Coprime 6 ∧ p.2.Coprime 6) := fun h => hn <|
        (Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ Nat.coprime_mul_iff_left.mpr h
      change (if p.1.Coprime 6 then 1 else 0) * (if p.2.Coprime 6 then moebius p.2 else 0) = 0
      by_cases h : p.1.Coprime 6
      · rw [ite_eq_right (show ¬p.2.Coprime 6 from fun h₂ => hc ⟨h, h₂⟩), mul_zero]
      · rw [ite_eq_right h, zero_mul]
  rw [hrestrict, coe_zeta_mul_moebius]
  split
  · rfl
  next h =>
    have hne : n ≠ 1 := fun hn => h (by simpa only [hn] using Nat.coprime_one_left 6)
    exact (one_apply_ne hne).symm

private theorem tail_mul_tail_zero {B n : ℕ} (hn : n ≤ B^2) :
    ((c - truncate B) * (c - truncate B)) n = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun p hp => ?_
  have hsmall : p.1 ≤ B ∨ p.2 ≤ B := by
    by_contra! hab
    have hprod := Nat.mul_lt_mul_of_lt_of_le hab.1 (Nat.le_of_lt hab.2)
      (Nat.lt_of_le_of_lt (Nat.zero_le B) hab.2)
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1, ← pow_two] at hprod
    exact (not_lt_of_ge hn) hprod
  change (c p.1 - truncate B p.1) * (c p.2 - truncate B p.2) = 0
  rcases hsmall with h | h <;> simp [truncate_apply, h]

private theorem coefficient_identity {B n : ℕ} (hl : B < n) (hh : n ≤ B^2) :
    c n = -((truncate B * truncate B) * u) n := by
  have hzero : (u * ((c - truncate B) * (c - truncate B))) n = 0 := by
    rw [mul_apply]
    refine sum_eq_zero fun p hp => ?_
    have hpn := Nat.mem_divisorsAntidiagonal.mp hp
    have hle : p.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hpn.2)
      ⟨p.1, by rw [← hpn.1, Nat.mul_comm]⟩
    rw [tail_mul_tail_zero (hle.trans hh), mul_zero]
  have hring : u * ((c - truncate B) * (c - truncate B)) =
      c - truncate B - truncate B + (truncate B * truncate B) * u := by
    calc
      _ = (u*c)*c - (u*c)*truncate B - (u*c)*truncate B +
          (truncate B * truncate B) * u := by ring
      _ = _ := by simp [u_mul_c]
  rw [hring] at hzero
  change c n - truncate B n - truncate B n + ((truncate B * truncate B) * u) n = 0 at hzero
  simp only [truncate_apply, ite_eq_right (not_le.mpr hl), sub_zero] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

private def atom (a : ℕ) (w : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = a ∧ n ≠ 0 then w else 0, by simp⟩

private theorem atom_apply (a n : ℕ) (w : ℤ) (hn : n ≠ 0) :
    atom a w n = if n = a then w else 0 := by
  change (if n = a ∧ n ≠ 0 then w else 0) = _
  simp [hn]

private def evaluate (n : ℕ) : ArithmeticFunction ℤ →+ ℤ where
  toFun f := f n
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ) (n : ℕ) :
    (∑ x ∈ s, f x) n = ∑ x ∈ s, f x n := map_sum (evaluate n) f s

private theorem truncate_eq_sum (B : ℕ) : truncate B = ∑ a ∈ Icc 1 B, atom a (c a) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [truncate_apply, eval_sum]
  simp_rw [atom_apply _ _ _ hn]
  by_cases h : n ≤ B
  · rw [ite_eq_left h, sum_eq_single_of_mem n (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, h⟩)]
    · simp
    · intro a _ hne
      simp [Ne.symm hne]
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun a ha => ite_eq_right fun heq => ?_
    exact h (heq ▸ (mem_Icc.mp ha).2)

private theorem atom_convolve {a n : ℕ} (ha : 0 < a) (hn : n ≠ 0) (w : ℤ)
    (f : ArithmeticFunction ℤ) :
    (atom a w * f) n = if a ∣ n then w * f (n / a) else 0 := by
  rw [mul_apply]
  by_cases hd : a ∣ n
  · rw [ite_eq_left hd, sum_eq_single (a, n / a)]
    · simp [atom_apply _ _ _ ha.ne']
    · intro p hp hne
      have hfirst : p.1 ≠ a := by
        intro heq
        have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hsecond : p.2 = n / a := by
          rw [← hprod, heq, Nat.mul_div_cancel_left _ ha]
        exact hne (Prod.ext heq hsecond)
      simp [atom_apply _ _ _ (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp), hfirst]
    · intro h
      exact (h (Nat.mem_divisorsAntidiagonal.mpr
        ⟨by rw [Nat.mul_comm, Nat.div_mul_cancel hd], hn⟩)).elim
  · rw [ite_eq_right hd]
    refine sum_eq_zero fun p hp => ?_
    have hfirst : p.1 ≠ a := fun heq => hd
      ⟨p.2, by rw [← heq, (Nat.mem_divisorsAntidiagonal.mp hp).1]⟩
    simp [atom_apply _ _ _ (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp), hfirst]

private theorem atom_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (w v : ℤ) :
    atom a w * atom b v = atom (a*b) (w*v) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [atom_convolve ha hn, atom_apply _ _ _ hn]
  by_cases heq : n = a*b
  · subst n
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ ha,
      atom_apply _ _ _ hb.ne', ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right heq]
    split
    · next hd =>
        have hprod : a * (n/a) = n := by rw [Nat.mul_comm, Nat.div_mul_cancel hd]
        have hpos : n/a ≠ 0 := by intro hz; rw [hz, mul_zero] at hprod; exact hn hprod.symm
        have hne : n/a ≠ b := fun h => heq (by rwa [h, eq_comm] at hprod)
        simp [atom_apply _ _ _ hpos, hne]
    · rfl

private theorem sum_u_eq_count (lo hi : ℕ) (hle : lo ≤ hi) :
    ∑ k ∈ Ioc lo hi, u k = (coprimeCount hi : ℤ) - coprimeCount lo := by
  have hsplit : Icc 1 hi \ Icc 1 lo = Ioc lo hi := by
    ext k
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    omega
  have hsub : Icc 1 lo ⊆ Icc 1 hi := fun _ hk =>
    let h := mem_Icc.mp hk
    mem_Icc.mpr ⟨h.1, h.2.trans hle⟩
  have hsum := sum_sdiff (f := u) hsub
  rw [hsplit] at hsum
  have hprefix (x : ℕ) : ∑ k ∈ Icc 1 x, u k = (coprimeCount x : ℤ) := by
    change (∑ k ∈ Icc 1 x, if k.Coprime 6 then (1 : ℤ) else 0) = _
    rw [← sum_filter]
    simp [coprimeCount]
  rw [hprefix, hprefix] at hsum
  exact eq_sub_of_add_eq hsum

private theorem sum_atom_convolve {t : ℕ} (ht : 0 < t) (w : ℤ) (L H : ℕ) (hle : L ≤ H) :
    ∑ n ∈ Ioc L H, (atom t w * u) n =
      w * ((coprimeCount (H/t) : ℤ) - coprimeCount (L/t)) := by
  have himage : (Ioc L H).filter (t ∣ ·) = (Ioc (L/t) (H/t)).image (t * ·) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hl, hh⟩, ⟨k, rfl⟩⟩
      exact ⟨k, ⟨(Nat.div_lt_iff_lt_mul ht).2 (by rwa [Nat.mul_comm]),
        (Nat.le_div_iff_mul_le ht).2 (by rwa [Nat.mul_comm])⟩, rfl⟩
    · rintro ⟨k, ⟨hl, hh⟩, rfl⟩
      exact ⟨⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul ht).1 hl,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ht).1 hh⟩, dvd_mul_right _ _⟩
  calc
    _ = ∑ n ∈ Ioc L H, if t ∣ n then w * u (n/t) else 0 := by
      exact sum_congr rfl fun n hn => atom_convolve ht (Nat.ne_zero_of_lt (mem_Ioc.mp hn).1) w u
    _ = ∑ n ∈ (Ioc L H).filter (t ∣ ·), w * u (n/t) := by rw [sum_filter]
    _ = ∑ k ∈ Ioc (L/t) (H/t), w * u k := by
      rw [himage, sum_image (fun a _ b _ h => Nat.mul_left_cancel ht h)]
      simp [Nat.mul_div_cancel_left _ ht]
    _ = _ := by rw [← mul_sum, sum_u_eq_count _ _ (Nat.div_le_div_right hle)]

private theorem truncate_square_convolve (B : ℕ) :
    (truncate B * truncate B) * u =
      ∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 B, (atom a (c a) * atom b (c b)) * u := by
  calc
    _ = (∑ a ∈ Icc 1 B, atom a (c a) * (∑ b ∈ Icc 1 B, atom b (c b))) * u := by
      rw [truncate_eq_sum, sum_mul]
    _ = ∑ a ∈ Icc 1 B, (atom a (c a) * (∑ b ∈ Icc 1 B, atom b (c b))) * u := sum_mul ..
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, sum_mul]

/-- The signed divisor-pair formula holds on any subinterval above `B` and through `B²`. -/
theorem interval_eq_signed_divisor_pairs {B L H : ℕ} (hBL : B ≤ L) (hLH : L ≤ H)
    (hH : H ≤ B^2) :
    ∑ n ∈ Ioc L H, c n =
      -(∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 B, c a * c b *
        ((coprimeCount (H/(a*b)) : ℤ) - coprimeCount (L/(a*b)))) := by
  calc
    _ = ∑ n ∈ Ioc L H, -((truncate B * truncate B) * u) n := by
      exact sum_congr rfl fun n hn => coefficient_identity
        (hBL.trans_lt (mem_Ioc.mp hn).1) ((mem_Ioc.mp hn).2.trans hH)
    _ = -∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 B, ∑ n ∈ Ioc L H, (atom a (c a) * atom b (c b) * u) n := by
      rw [sum_neg_distrib]
      apply congrArg Neg.neg
      calc
        _ = ∑ n ∈ Ioc L H, ∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 B,
            (atom a (c a) * atom b (c b) * u) n := by
          refine sum_congr rfl fun n _ => ?_
          rw [truncate_square_convolve, eval_sum]
          exact sum_congr rfl fun a _ => eval_sum _ (fun b => atom a (c a) * atom b (c b) * u) n
        _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      apply congrArg Neg.neg
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have ha' : 0 < a := (mem_Icc.mp ha).1
      have hb' : 0 < b := (mem_Icc.mp hb).1
      simp only [atom_mul ha' hb']
      exact sum_atom_convolve (Nat.mul_pos ha' hb') _ L H hLH

/-- The actual common interior is the negative ordered divisor-pair count with Möbius signs. -/
theorem common_interior_eq_signed_divisor_pairs {B : ℕ} (hB : 3 ≤ B) :
    ∑ n ∈ Ioc (interiorLower B) (B^2), c n =
      -(∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 B, c a * c b *
        ((coprimeCount (B^2/(a*b)) : ℤ) - coprimeCount (interiorLower B/(a*b)))) := by
  apply interval_eq_signed_divisor_pairs _ _ le_rfl
  · unfold interiorLower
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    rw [add_sq]
    omega
  · unfold interiorLower
    have hsq : 2 * B ≤ B^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right B (by omega)
    rw [add_sq]
    omega

end QuotientInterior
