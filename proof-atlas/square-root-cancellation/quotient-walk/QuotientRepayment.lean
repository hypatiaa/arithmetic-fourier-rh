import QuotientVariation
import QuotientPrimeSupply

open Filter Finset QuotientCells QuotientVariation QuotientPrimeSupply

namespace QuotientRepayment

/-- Sum of magnitudes of the actual class steps indexed by this prime family. -/
noncomputable def payment (B d : ℕ) : ℝ :=
  ∑ p ∈ familyPrimes B d, |(classStep B (endpoints B (d*p)) : ℝ)|

noncomputable def reciprocal (B d : ℕ) : ℝ := ∑ p ∈ familyPrimes B d, (p : ℝ)⁻¹

private theorem count_floor {x t : ℕ} (ht : 0 < t) :
    |(count (x/t) : ℝ) - (x : ℝ)/(3*t)| ≤ 1 := by
  have h : 3*count (x/t) ≤ x/t+2 ∧ x/t ≤ 3*count (x/t)+2 := by unfold count; omega
  have ha := Nat.mul_le_mul_right t h.1
  have hb := Nat.mul_le_mul_right t h.2
  have hq := Nat.div_mul_le_self x t
  have hr : x < (x/t+1)*t := (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_self _)
  have h1 : 3*count (x/t)*t ≤ x+2*t := by nlinarith
  have h2 : x ≤ 3*count (x/t)*t+3*t := by nlinarith
  have h1' : 3*(count (x/t):ℝ)*t ≤ x+2*t := by exact_mod_cast h1
  have h2' : (x:ℝ) ≤ 3*(count (x/t):ℝ)*t+3*t := by exact_mod_cast h2
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith
  · rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith

/-- Uniform additive error after replacing the actual kernel by its leading density
throughout the moving short window. -/
theorem kernel_approx {B t : ℕ} (hB : 2 ≤ B) (hw : B < t) :
    |(kernel B t : ℝ) - (B : ℝ)^2/(6*t)| ≤ 3 := by
  have ht : 0 < t := by omega
  have hL : lower B = B^2/2 + B := by
    unfold lower
    rw [show (B+1)^2=B^2+2*B+1 by ring]
    omega
  have hs : 2*B ≤ B^2 := by nlinarith [Nat.mul_le_mul_right B hB]
  have hl : lower B ≤ B^2 := by omega
  have hcnt : count (lower B/t) ≤ count (B^2/t) := by
    have := (Nat.div_le_div_right hl : lower B/t ≤ B^2/t)
    unfold count
    omega
  have hup := (abs_le.mp (count_floor (x := B^2) ht))
  have hlow := (abs_le.mp (count_floor (x := lower B) ht))
  have hL1 : B^2 ≤ 2*(lower B) := by omega
  have hL2 : 2*(lower B) ≤ B^2+2*t := by omega
  have h1 : (B:ℝ)^2 ≤ 2*(lower B : ℝ) := by exact_mod_cast hL1
  have h2 : 2*(lower B : ℝ) ≤ (B:ℝ)^2+2*t := by exact_mod_cast hL2
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  push_cast at hup
  have hadj : 0 ≤ (lower B : ℝ)/(3*t) - (B:ℝ)^2/(6*t) ∧
      (lower B : ℝ)/(3*t) - (B:ℝ)^2/(6*t) ≤ 1 := by
    constructor <;> field_simp <;> linarith
  rw [kernel, Nat.cast_sub hcnt, abs_le]
  have hscale : (B:ℝ)^2/(3*t) = 2*((B:ℝ)^2/(6*t)) := by field_simp; ring
  constructor <;> linarith [hup.1,hup.2,hlow.1,hlow.2,hadj.1,hadj.2]

private theorem family_card {B d : ℕ} (hd : 2 ≤ d) : (familyPrimes B d).card ≤ B := by
  have h := card_filter_le (Ioc (B/d) (6*B/(5*d))) (fun p => p.Prime ∧ 7 < p)
  rw [Nat.card_Ioc] at h
  have hh : 6*B/(5*d) ≤ B := by
    apply Nat.div_le_of_le_mul
    nlinarith [Nat.mul_le_mul_right B hd]
  exact h.trans ((Nat.sub_le _ _).trans hh)

private theorem payment_error {B d m : ℕ} (hB : 100 ≤ B) (hd : 2 ≤ d)
    (hm : ∀ p ∈ familyPrimes B d, |(classStep B (endpoints B (d*p)) : ℝ)| =
      (m : ℝ)*kernel B (d*p)) :
    |payment B d - ((m : ℝ)/(6*d))*(B : ℝ)^2*reciprocal B d| ≤ 3*(m:ℝ)*B := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsum : payment B d - ((m : ℝ)/(6*d))*(B : ℝ)^2*reciprocal B d =
      ∑ p ∈ familyPrimes B d, (m:ℝ)*((kernel B (d*p) : ℝ) - (B:ℝ)^2/(6*(d*p:ℕ))) := by
    rw [payment, reciprocal, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [hm p hp]
    push_cast
    ring
  rw [hsum]
  calc
    _ ≤ ∑ p ∈ familyPrimes B d, |(m:ℝ)*((kernel B (d*p) : ℝ) - (B:ℝ)^2/(6*(d*p:ℕ)))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ familyPrimes B d, (m:ℝ)*3 := by
      refine sum_le_sum fun p hp => ?_
      have hh := ((mem_familyPrimes (by omega : 0 < d)).1 hp).2.2.1
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (kernel_approx (by omega) hh) (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have hc : ((familyPrimes B d).card : ℝ) ≤ B := by exact_mod_cast family_card (B := B) hd
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m)]

private theorem normalized_payment {d m : ℕ} (hd : 2 ≤ d) (c : ℝ)
    (hprime : Tendsto (fun B : ℕ => Real.log B * reciprocal B d) atTop (nhds c))
    (hm : ∀ B, 100 ≤ B → ∀ p ∈ familyPrimes B d, |(classStep B (endpoints B (d*p)) : ℝ)| =
      (m : ℝ)*kernel B (d*p)) :
    Tendsto (fun B : ℕ => Real.log B/(B:ℝ)^2 * payment B d) atTop (nhds ((m:ℝ)/(6*d)*c)) := by
  have herr : Tendsto (fun B : ℕ => Real.log B/(B:ℝ)^2 * payment B d -
      (m:ℝ)/(6*d)*(Real.log B * reciprocal B d)) atTop (nhds 0) := by
    have hlog : Tendsto (fun B : ℕ => Real.log B / (B:ℝ)) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    apply squeeze_zero_norm' _ (by simpa using (hlog.const_mul (3*(m:ℝ))))
    filter_upwards [eventually_ge_atTop (100 : ℕ)] with B hB
    have hB' : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
    have hl := Real.log_nonneg (show 1 ≤ (B:ℝ) by exact_mod_cast (show 1≤B by omega))
    have he := payment_error hB hd (hm B hB)
    rw [Real.norm_eq_abs, show Real.log B/(B:ℝ)^2 * payment B d -
        (m:ℝ)/(6*d)*(Real.log B * reciprocal B d) =
        (Real.log B/(B:ℝ)^2)*(payment B d - ((m : ℝ)/(6*d))*(B : ℝ)^2*reciprocal B d) by
      field_simp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log B/(B:ℝ)^2)]
    calc
      _ ≤ (Real.log B/(B:ℝ)^2)*(3*m*B) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by field_simp
  simpa [sub_add_cancel] using herr.add (hprime.const_mul ((m:ℝ)/(6*d)))

/-- A common nonzero reciprocal-prime limit yields the exact upward/downward ratio
for the two families of isolated classes. -/
theorem ratio_of_reciprocal_windows {c : ℝ} (hc : c ≠ 0)
    (h5 : Tendsto (fun B : ℕ => Real.log B * reciprocal B 5) atTop (nhds c))
    (h35 : Tendsto (fun B : ℕ => Real.log B * reciprocal B 35) atTop (nhds c)) :
    Tendsto (fun B : ℕ => payment B 35 / payment B 5) atTop (nhds (3/7 : ℝ)) := by
  have hd := normalized_payment (m := 2) (by decide : 2 ≤ 5) c h5 (by
    intro B hB p hp
    obtain ⟨hpp, h7, hl, hh⟩ := (mem_familyPrimes (by decide : 0<5)).1 hp
    rw [five_step hB hpp h7 hl hh]
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (kernel B (5*p)))]
    norm_num)
  have hu := normalized_payment (m := 6) (by decide : 2 ≤ 35) c h35 (by
    intro B hB p hp
    obtain ⟨hpp, h7, hl, hh⟩ := (mem_familyPrimes (by decide : 0<35)).1 hp
    rw [thirtyfive_step hB hpp h7 hl hh]
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    norm_num)
  have hh := hu.div hd (by norm_num; exact hc)
  have hr : ((6:ℕ):ℝ)/(6*(35:ℕ))*c / (((2:ℕ):ℝ)/(6*(5:ℕ))*c) = 3/7 := by
    field_simp
    ring
  rw [← hr]
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with B hB
  have h1 : 1 < (B:ℝ) := by exact_mod_cast (show 1<B by omega)
  have hpos : Real.log B/(B:ℝ)^2 ≠ 0 := div_ne_zero (Real.log_pos h1).ne' (by positivity)
  exact mul_div_mul_left _ _ hpos

end QuotientRepayment
