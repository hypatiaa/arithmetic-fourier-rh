import BandCutoff
import Period6Primitive
import SmallDivisorProduct
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset MeasureTheory

namespace MobiusBand

/-- Exact averaged rounding residual at product q. -/
noncomputable def residual (x q : ℝ) : ℝ :=
  (q / x) * (primitive (2*x/q) - primitive (x/q) -
    2 * (primitive (x/q) - primitive (x/(2*q))))

noncomputable def rhoDiff (q t : ℝ) : ℝ := rho (t/q) - rho (t/(2*q))

theorem intervalIntegrable_rhoDiff (q a b : ℝ) :
    IntervalIntegrable (rhoDiff q) volume a b := by
  apply intervalIntegrable_const.mono_fun' (g := fun _ : ℝ ↦ (4 : ℝ) / 3)
    ((measurable_rho.comp (measurable_id.div_const _)).sub
      (measurable_rho.comp (measurable_id.div_const _))).aestronglyMeasurable
  filter_upwards with t
  change ‖rhoDiff q t‖ ≤ (4 : ℝ) / 3
  rw [Real.norm_eq_abs, rhoDiff]
  exact (abs_sub _ _).trans (by linarith [abs_rho_le (t/q), abs_rho_le (t/(2*q))])

private theorem intervalIntegrable_rhoDiv (q a b : ℝ) :
    IntervalIntegrable (fun t ↦ rho (t/q)) volume a b :=
  intervalIntegrable_const.mono_fun' (g := fun _ : ℝ ↦ (2 : ℝ) / 3)
    (measurable_rho.comp (measurable_id.div_const _)).aestronglyMeasurable
    (ae_of_all _ (fun t ↦ by simpa only [Real.norm_eq_abs] using abs_rho_le (t/q)))

theorem residual_eq_integral {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    residual x q = (∫ t in x..2*x, rhoDiff q t) / x := by
  unfold residual rhoDiff
  rw [intervalIntegral.integral_sub (intervalIntegrable_rhoDiv q x (2*x))
    (intervalIntegrable_rhoDiv (2*q) x (2*x)),
    intervalIntegral.integral_comp_div rho hq.ne',
    intervalIntegral.integral_comp_div rho (show 2*q ≠ 0 by positivity)]
  simp only [smul_eq_mul, integral_rho]
  rw [show 2*x/(2*q) = x/q by ring]
  field_simp

theorem abs_residual_le {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    |residual x q| ≤ min (4/3) (2*q/x) := by
  apply le_min
  · rw [residual_eq_integral hx hq, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (4 : ℝ) / 3) (a := x) (b := 2*x) (f := rhoDiff q) (fun t _ ↦ by
        rw [Real.norm_eq_abs, rhoDiff]
        exact (abs_sub _ _).trans (by linarith [abs_rho_le (t/q), abs_rho_le (t/(2*q))]))
    rw [Real.norm_eq_abs, show 2*x-x = x by ring, abs_of_pos hx] at h
    linarith
  · rw [residual, abs_mul, abs_of_pos (div_pos hq hx)]
    have h1 := abs_primitive_sub_le (x/q) (2*x/q)
    have h2 := abs_primitive_sub_le (x/(2*q)) (x/q)
    have h := (abs_sub (primitive (2*x/q) - primitive (x/q))
        (2 * (primitive (x/q) - primitive (x/(2*q))))).trans
          (show _ ≤ (2 : ℝ) by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith)
    calc
      _ ≤ (q/x) * 2 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

private theorem realCount_sub_eq {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    realCount (t/q) - realCount ((t/2)/q) = t/(6*q) + rhoDiff q t := by
  have h (y : ℝ) (hy : 0 ≤ y) : realCount y = rho y + y / 3 := by
    rw [rho_eq_count_sub hy]
    change ((coprimeSixCount y : ℕ) : ℝ) = _
    ring
  rw [h _ (by positivity), h _ (by positivity), rhoDiff,
    show t/2/q = t/(2*q) by ring]
  field_simp
  ring

noncomputable def reciprocalPrefix (B : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 B, (QuotientInterior.c a : ℝ) / a

noncomputable def pairTerm (x : ℝ) (a b : ℕ) : ℝ :=
  (QuotientInterior.c a : ℝ) * (QuotientInterior.c b : ℝ) * residual x (a*b : ℕ)

private theorem average_kernel {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    (∫ t in x..2*x, t/(6*q) + rhoDiff q t) / x = x/(4*q) + residual x q := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ t/(6*q)) volume x (2*x) :=
    (continuous_id.div_const _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi (intervalIntegrable_rhoDiff q x (2*x)),
    add_div, ← residual_eq_integral hx hq,
    intervalIntegral.integral_div, integral_id]
  field_simp
  ring

theorem average_eq_signed_pairs (x : ℝ) (hx : 8 ≤ x) :
    U x = -(x/4) * (reciprocalPrefix (pairCutoff x))^2 -
      ∑ a ∈ Icc 1 (pairCutoff x), ∑ b ∈ Icc 1 (pairCutoff x), pairTerm x a b := by
  let s := Finset.Icc 1 (pairCutoff x)
  let w (a : ℕ) : ℝ := QuotientInterior.c a
  let f (a b : ℕ) (t : ℝ) := t/(6*((a*b : ℕ) : ℝ)) + rhoDiff (a*b : ℕ) t
  have hx0 : 0 < x := by linarith
  have hpos {a : ℕ} (ha : a ∈ s) : 0 < a := (mem_Icc.mp ha).1
  have hV : Set.EqOn V (fun t ↦ -(∑ a ∈ s, ∑ b ∈ s, w a * w b * f a b t))
      (Set.uIcc x (2*x)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [V_eq_realCount hx ht.1 ht.2]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have hab : (0 : ℝ) < (a*b : ℕ) := by exact_mod_cast Nat.mul_pos (hpos ha) (hpos hb)
    rw [realCount_sub_eq (hx0.le.trans ht.1) hab]
  have hf (a b : ℕ) : IntervalIntegrable (f a b) volume x (2*x) :=
    ((continuous_id.div_const _).intervalIntegrable _ _).add (intervalIntegrable_rhoDiff _ _ _)
  have hw (a b : ℕ) : IntervalIntegrable (fun t ↦ w a * w b * f a b t) volume x (2*x) :=
    (hf a b).const_mul _
  unfold U
  have hs (a : ℕ) : IntervalIntegrable (fun t ↦ ∑ b ∈ s, w a * w b * f a b t) volume x (2*x) := by
    have he : (∑ b ∈ s, fun t ↦ w a * w b * f a b t) =
        (fun t ↦ ∑ b ∈ s, w a * w b * f a b t) := by
      funext t
      rw [Finset.sum_apply]
    rw [← he]
    exact IntervalIntegrable.sum s (fun b _ ↦ hw a b)
  rw [intervalIntegral.integral_congr hV, intervalIntegral.integral_neg,
    intervalIntegral.integral_finsetSum (fun a _ ↦ hs a),
    neg_div]
  simp_rw [intervalIntegral.integral_finsetSum (fun b _ ↦ hw _ b), intervalIntegral.integral_const_mul]
  rw [Finset.sum_div]
  simp_rw [Finset.sum_div, mul_div_assoc]
  have hmain : (∑ a ∈ s, ∑ b ∈ s, w a * w b * (x / (4 * ((a*b : ℕ) : ℝ)))) =
      (x/4) * (reciprocalPrefix (pairCutoff x))^2 := by
    unfold reciprocalPrefix
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (hpos ha).ne'
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (hpos hb).ne'
    push_cast
    field_simp
    ring
  calc
    _ = -(∑ a ∈ s, ∑ b ∈ s, w a * w b *
        (x/(4*((a*b : ℕ) : ℝ)) + residual x (a*b : ℕ))) := by
      apply congrArg Neg.neg
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      exact congrArg (fun z ↦ w a * w b * z)
        (average_kernel hx0 (by exact_mod_cast Nat.mul_pos (hpos ha) (hpos hb)))
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, hmain]
      change -((x/4) * (reciprocalPrefix (pairCutoff x))^2 +
        ∑ a ∈ s, ∑ b ∈ s, pairTerm x a b) = _
      ring

/-- Integer product cutoff in the one-average remainder. -/
noncomputable def productCutoff (x : ℝ) : ℕ := ⌊x ^ (3/4 : ℝ)⌋₊

noncomputable def smallPairs (x : ℝ) : ℝ :=
  ∑ a ∈ Icc 1 (pairCutoff x),
    ∑ b ∈ (Icc 1 (pairCutoff x)).filter (fun b ↦ a*b ≤ productCutoff x), pairTerm x a b

noncomputable def largeDiagonal (x : ℝ) : ℝ :=
  ∑ a ∈ (Icc 1 (pairCutoff x)).filter (fun a ↦ productCutoff x < a*a), pairTerm x a a

/-- The signed off-diagonal contribution with products above the cutoff. -/
noncomputable def signedRemainder (x : ℝ) : ℝ :=
  -(∑ a ∈ Icc 1 (pairCutoff x),
    ∑ b ∈ (Icc 1 (pairCutoff x)).filter (fun b ↦ productCutoff x < a*b ∧ a ≠ b), pairTerm x a b)

private theorem sum_split (x : ℝ) :
    (∑ a ∈ Icc 1 (pairCutoff x), ∑ b ∈ Icc 1 (pairCutoff x), pairTerm x a b) =
    smallPairs x + largeDiagonal x - signedRemainder x := by
  let s := Icc 1 (pairCutoff x)
  unfold smallPairs largeDiagonal signedRemainder
  rw [sub_neg_eq_add, Finset.sum_filter (s := s)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_filter, Finset.sum_filter]
  have hd : (if productCutoff x < a*a then pairTerm x a a else 0) =
      ∑ b ∈ s, if productCutoff x < a*b ∧ a = b then pairTerm x a b else 0 := by
    symm
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (fun h ↦ (h ha).elim)]
    simp
  rw [hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a*b ≤ productCutoff x
  · simp [h, not_lt_of_ge h]
  · by_cases he : a = b
    · subst b
      simp [h, lt_of_not_ge h]
    · simp [h, he]

theorem average_eq_signed_remainder (x : ℝ) (hx : 8 ≤ x) :
    U x = -(x/4) * (reciprocalPrefix (pairCutoff x))^2 + signedRemainder x -
      (smallPairs x + largeDiagonal x) := by
  rw [average_eq_signed_pairs x hx, sum_split]
  ring

private theorem abs_pairTerm_le {x : ℝ} (hx : 0 < x) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    |pairTerm x a b| ≤ min (4/3) (2*(a*b : ℕ)/x) := by
  rw [pairTerm, abs_mul, abs_mul]
  have h := mul_le_mul (abs_restricted_moebius_le_one a) (abs_restricted_moebius_le_one b)
    (abs_nonneg _) zero_le_one
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
  simp only [one_mul]
  exact abs_residual_le hx (by exact_mod_cast Nat.mul_pos ha hb)

theorem abs_largeDiagonal_le (x : ℝ) (hx : 0 < x) :
    |largeDiagonal x| ≤ (4/3) * (pairCutoff x : ℝ) := by
  unfold largeDiagonal
  let s := (Icc 1 (pairCutoff x)).filter (fun a ↦ productCutoff x < a*a)
  calc
    _ ≤ ∑ a ∈ s, |pairTerm x a a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ s, (4/3 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      have h : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
      exact (abs_pairTerm_le hx h h).trans (min_le_left _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast (Finset.card_filter_le (s := Icc 1 (pairCutoff x)) _).trans
        (by simp [Nat.card_Icc])

theorem abs_smallPairs_harmonic (x : ℝ) (hx : 0 < x) :
    |smallPairs x| ≤ ∑ a ∈ Icc 1 (pairCutoff x),
      (2/x) * (productCutoff x : ℝ)^2 / a := by
  unfold smallPairs
  let P (a b : ℕ) := if a = 0 ∨ b = 0 then 0 else pairTerm x a b
  have h := small_divisor_product_bound (pairCutoff x) (productCutoff x) 1 (2/x)
    (by positivity) P (fun a b _ ↦ by
      by_cases hzero : a = 0 ∨ b = 0
      · simp only [P, ite_eq_left hzero, abs_zero]
        positivity
      · rw [show P a b = pairTerm x a b by simp [P, hzero], pow_one]
        have ha : 0 < a := by omega
        have hb : 0 < b := by omega
        refine (abs_pairTerm_le hx ha hb).trans ((min_le_right _ _).trans (le_of_eq ?_))
        ring)
  have he : (∑ a ∈ Icc 1 (pairCutoff x),
      ∑ b ∈ (Icc 1 (pairCutoff x)).filter (fun b ↦ a*b ≤ productCutoff x), P a b) =
      ∑ a ∈ Icc 1 (pairCutoff x),
        ∑ b ∈ (Icc 1 (pairCutoff x)).filter (fun b ↦ a*b ≤ productCutoff x), pairTerm x a b := by
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have ha' : a ≠ 0 := (show 0 < a from (mem_Icc.mp ha).1).ne'
    have hb' : b ≠ 0 := (show 0 < b from (mem_Icc.mp (mem_filter.mp hb).1).1).ne'
    simp [P, ha', hb']
  rwa [he] at h

private theorem productCutoff_sq_le (x : ℝ) (hx : 0 < x) :
    (productCutoff x : ℝ)^2 ≤ x * Real.sqrt x := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (productCutoff x))
    (Nat.floor_le (show 0 ≤ x ^ (3/4 : ℝ) by positivity)) 2
  change (productCutoff x : ℝ)^2 ≤ (x ^ (3/4 : ℝ))^2 at h
  rw [← Real.rpow_mul_natCast hx.le,
    show (3/4 : ℝ) * (2 : ℕ) = 1 + 1/2 by norm_num,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow] at h
  exact h

theorem abs_smallPairs_log (x : ℝ) (hx : 8 ≤ x) :
    |smallPairs x| ≤ 2 * Real.sqrt x * (1 + Real.log (2*x)) := by
  have hx0 : 0 < x := by linarith
  have hB : (pairCutoff x : ℝ) ≤ 2*x := by
    refine (pairCutoff_cast_le_sqrt x).trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx)]
  have hH : (harmonic (pairCutoff x) : ℝ) ≤ 1 + Real.log (2*x) := by
    by_cases h0 : pairCutoff x = 0
    · simp [h0]
      exact (Real.log_nonneg (by linarith : 1 ≤ 2*x)).trans (by linarith)
    · have hpos : (0 : ℝ) < pairCutoff x := by exact_mod_cast Nat.pos_of_ne_zero h0
      exact (harmonic_le_one_add_log _).trans (add_le_add_right (Real.log_le_log hpos hB) 1)
  have hK : (2/x)*(productCutoff x : ℝ)^2 ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ (2/x)*(x * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (productCutoff_sq_le x hx0) (by positivity)
      _ = _ := by field_simp
  have hh : 0 ≤ (harmonic (pairCutoff x) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    positivity
  calc
    _ ≤ ∑ a ∈ Icc 1 (pairCutoff x), (2/x) * (productCutoff x : ℝ)^2 / a :=
      abs_smallPairs_harmonic x hx0
    _ = (2/x)*(productCutoff x : ℝ)^2 * (harmonic (pairCutoff x) : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Finset.mul_sum, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul hK hH hh (by positivity)

/-- The one-sided target remaining after the small products and diagonal are charged. -/
def avgMobiusOpen : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 8 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → signedRemainder x ≤ C * x ^ (1/2+ε)

theorem upper_U_of_avgMobiusOpen (h : avgMobiusOpen) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 8 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      U x ≤ C * x ^ (1/2+ε) := by
  obtain ⟨C, hC, x₀, hx₀, hE⟩ := h ε hε
  refine ⟨C + 7 + 2/ε, by positivity, x₀, hx₀, fun x hxx ↦ ?_⟩
  have hx := hx₀.trans hxx
  have hx0 : 0 < x := by linarith
  have hp : 1 ≤ x^ε := Real.one_le_rpow (by linarith) hε.le
  have hl : 1 + Real.log (2*x) ≤ (2 + 1/ε)*x^ε := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hlx := Real.log_le_rpow_div hx0.le hε
    rw [add_mul, one_div_mul_eq_div]
    linarith
  have hs := (abs_smallPairs_log x hx).trans
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * Real.sqrt x))
  have hb : (pairCutoff x : ℝ) ≤ 2 * Real.sqrt x := by
    refine (pairCutoff_cast_le_sqrt x).trans ?_
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx0.le]
    linarith
  have hd := (abs_largeDiagonal_le x hx0).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4/3))
  have hmul : (4/3) * (2*Real.sqrt x) ≤ (4/3) * (2*Real.sqrt x) * x^ε := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (4/3) * (2*Real.sqrt x) by positivity)
  have hdx := hd.trans hmul
  have he := hE x hxx
  rw [Real.rpow_add hx0, ← Real.sqrt_eq_rpow] at he ⊢
  rw [average_eq_signed_remainder x hx]
  have hmain : -(x/4) * reciprocalPrefix (pairCutoff x)^2 ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hsp := neg_abs_le (smallPairs x)
  have hdp := neg_abs_le (largeDiagonal x)
  calc
    _ ≤ C * (Real.sqrt x * x^ε) +
        2 * Real.sqrt x * ((2 + 1/ε) * x^ε) + (4/3) * (2*Real.sqrt x) * x^ε := by linarith
    _ = (C + (20/3) + 2/ε) * (Real.sqrt x * x^ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : C + (20/3) + 2/ε ≤ C + 7 + 2/ε)
      (by positivity)

end MobiusBand
