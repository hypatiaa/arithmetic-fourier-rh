import MainAssembly
import Mathlib.NumberTheory.Chebyshev

/-!
# Part VI, Section 5, and Section 45 Analytic/Elementary Closures (`arXiv:2611.38136v1`)

Closes six concrete sub-holes of Baiying Liu's written proof architecture
(*On a complete written proof of the Riemann Hypothesis*, `arXiv:2611.38136v1`,
27 Nov 2026; following Sernau `[65]` and Alpöge `[3]`) on the concrete prime
remainder `liuRemainder q0 chi c x` and parameter hierarchy:

1. `liuRemainder_step_le` (`Prop 47.1`, p. 550): integer-to-real cutoff
   variation `R(y) - R(⌊y⌋) ≤ (2 (log 4 + 4)) / y` for `y ≥ 2`;
2. `liuRemainder_head_le` (`Lemma 46.1`, p. 547): explicit finite upper bound `M ≥ 0`
   on `(1, X0]`;
3. `prop_5_3_index_and_rank_bounds` (`Prop 5.3`, p. 31): `(1 - 4/b²) D ≥ D/2`
   and `0 ≤ I0 = 10 f a B³ log(1 + 2 b²) ≤ 30 L` for `b ≥ 3`, `B = log b ≥ 128`;
4. `section_45_short_vector_bound` (`§45`, p. 546): `s (2 x1² b² + b) ≤ D b`
   from `s ≤ 4 D / b²`, `x1⁴ ≤ b`, `b ≥ 128`;
5. `prop_46_2_three_lines_exponent` (`Prop 46.2`, p. 548): convexity exponent
   `2 κ (1 - λ) - λ ≤ -5(β - 1/2)/12` for `κ = (β - 1/2)/8`, `λ = (σ - 1/2)/(3/2)`;
6. `prop_46_2_bad_prime_avoidance` (`Prop 46.2`, p. 549): a divergent prime-reciprocal
   class `P` contains an element outside any convergent bad subset `B`.

Combining these proved closures eliminates `h_diff`, `h_head`, `hn_half`, `hI0_nonneg`,
`hI0`, `hL_nonneg`, and `hsb` from `ReducedLiuCoreHoles`, leaving only the deep
Parts II–V automorphic/covolume/determinant witnesses and the Part VI twist-box
exclusion as explicit hypotheses cleanly routed to Mathlib's `RiemannHypothesis`.

Attribution:
- Mathematical source: Baiying Liu (`arXiv:2611.38136v1`, §§5, 45, 46, 47), Sernau `[65]`, Alpöge `[3]`.
- Formalization workspace prepared for `saphir` (Vision seat).
-/

noncomputable section

namespace RHAssembly.PartVI

open Finset ArithmeticFunction
open RHAssembly
open RHAssembly.LiuSpine

/-- Concrete Liu prime weight `λ_{q0}(n) = 1_{n ≡ 1 (mod q0)} Λ(n) (1 - χ(n))`
(`arXiv:2611.38136v1`, §2.1 & §46.1 p. 546). -/
def liuLambda (q0 : ℕ) (chi : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % q0 = 1 then ArithmeticFunction.vonMangoldt n * (1 - chi n) else 0

/-- Concrete Liu one-sided prime remainder
`R_{q0, χ}(x) = ∑_{1 ≤ n ≤ x} λ_{q0}(n) (n⁻¹ - x⁻¹) - (log x) / φ(q0) - c`
(`arXiv:2611.38136v1`, §46.1 p. 546). -/
def liuRemainder (q0 : ℕ) (chi : ℕ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLambda q0 chi n * ((n : ℝ)⁻¹ - x⁻¹)) -
    Real.log x / (Nat.totient q0 : ℝ) - c

theorem liuLambda_nonneg {q0 : ℕ} {chi : ℕ → ℝ}
    (hchi : ∀ n : ℕ, |chi n| ≤ 1) (n : ℕ) :
    0 ≤ liuLambda q0 chi n := by
  unfold liuLambda
  split_ifs
  · have hc : chi n ≤ 1 := (abs_le.mp (hchi n)).2
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr hc)
  · exact le_rfl

theorem liuLambda_le_two_vonMangoldt {q0 : ℕ} {chi : ℕ → ℝ}
    (hchi : ∀ n : ℕ, |chi n| ≤ 1) (n : ℕ) :
    liuLambda q0 chi n ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  unfold liuLambda
  have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  split_ifs
  · have hc : -1 ≤ chi n := (abs_le.mp (hchi n)).1
    have hsub : 1 - chi n ≤ 2 := by linarith
    calc
      ArithmeticFunction.vonMangoldt n * (1 - chi n)
          ≤ ArithmeticFunction.vonMangoldt n * 2 := mul_le_mul_of_nonneg_left hsub hvm
      _ = 2 * ArithmeticFunction.vonMangoldt n := by ring
  · linarith

private theorem sum_Icc_one_vonMangoldt_le {N : ℕ} :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) ≤
      (Real.log 4 + 4) * (N : ℝ) := by
  have hpsi : Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Icc 0 N, ArithmeticFunction.vonMangoldt n := by
    simpa [Nat.floor_natCast] using Chebyshev.psi_eq_sum_Icc (N : ℝ)
  have hsplit :
      (∑ n ∈ Finset.Icc 0 N, ArithmeticFunction.vonMangoldt n) =
        ArithmeticFunction.vonMangoldt 0 + ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
    congr 1
  have hzero : ArithmeticFunction.vonMangoldt 0 = 0 := by simp
  have hsum_eq : (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi (N : ℝ) := by
    linarith [hpsi, hsplit, hzero]
  rw [hsum_eq]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)

/-- **Hole 1 closed (`Prop 47.1`, p. 550):** Integer-to-real cutoff variation step
`liuRemainder q0 chi c y - liuRemainder q0 chi c ⌊y⌋₊ ≤ (2 * (Real.log 4 + 4)) / y`
for `0 < q0`, `|chi n| ≤ 1`, and `2 ≤ y`. -/
theorem liuRemainder_step_le {q0 : ℕ} (hq0 : 0 < q0) {chi : ℕ → ℝ}
    (hchi : ∀ n : ℕ, |chi n| ≤ 1) (c : ℝ) {y : ℝ} (hy : 2 ≤ y) :
    liuRemainder q0 chi c y - liuRemainder q0 chi c (Nat.floor y : ℝ) ≤
      (2 * (Real.log 4 + 4)) / y := by
  let N : ℕ := Nat.floor y
  have hN_ge2 : 2 ≤ N := Nat.le_floor hy
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le_y : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt_N1 : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have hy_pos : 0 < y := by linarith
  have hfl_N : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
  have hdiff_inv_nonneg : 0 ≤ (N : ℝ)⁻¹ - y⁻¹ := by
    rw [sub_nonneg]
    exact inv_anti₀ hN_real_pos hN_le_y
  have hphi_nonneg : (0 : ℝ) ≤ (Nat.totient q0 : ℝ) := Nat.cast_nonneg _
  have hlog_le : Real.log (N : ℝ) ≤ Real.log y := Real.log_le_log hN_real_pos hN_le_y
  have hlog_term :
      -(Real.log y / (Nat.totient q0 : ℝ)) - -(Real.log (N : ℝ) / (Nat.totient q0 : ℝ)) ≤ 0 := by
    have hdiv : Real.log (N : ℝ) / (Nat.totient q0 : ℝ) ≤ Real.log y / (Nat.totient q0 : ℝ) :=
      div_le_div_of_nonneg_right hlog_le hphi_nonneg
    linarith
  have hsum_diff :
      (∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n * ((n : ℝ)⁻¹ - y⁻¹)) -
        (∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n * ((n : ℝ)⁻¹ - (N : ℝ)⁻¹)) =
        (∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n) * ((N : ℝ)⁻¹ - y⁻¹) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hlam_sum_le :
      (∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n) ≤ 2 * (Real.log 4 + 4) * (N : ℝ) := by
    calc
      (∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n)
          ≤ ∑ n ∈ Finset.Icc 1 N, 2 * ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum fun n _ => liuLambda_le_two_vonMangoldt hchi n
      _ = 2 * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((Real.log 4 + 4) * (N : ℝ)) := mul_le_mul_of_nonneg_left sum_Icc_one_vonMangoldt_le (by norm_num)
      _ = 2 * (Real.log 4 + 4) * (N : ℝ) := by ring
  have hN_mul_inv : (N : ℝ) * ((N : ℝ)⁻¹ - y⁻¹) ≤ 1 / y := by
    have hmul : (N : ℝ) * ((N : ℝ)⁻¹ - y⁻¹) = (y - (N : ℝ)) / y := by
      field_simp [hN_real_pos.ne', hy_pos.ne']
    rw [hmul]
    exact div_le_div_of_nonneg_right (by linarith) hy_pos.le
  have _hq0_pos : 0 < q0 := hq0
  have hrem_eq :
      liuRemainder q0 chi c y - liuRemainder q0 chi c (N : ℝ) =
        ((∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n) * ((N : ℝ)⁻¹ - y⁻¹)) +
          (-(Real.log y / (Nat.totient q0 : ℝ)) - -(Real.log (N : ℝ) / (Nat.totient q0 : ℝ))) := by
    unfold liuRemainder
    rw [hfl_N]
    change (∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n * ((n : ℝ)⁻¹ - y⁻¹)) -
        Real.log y / (Nat.totient q0 : ℝ) - c -
        ((∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n * ((n : ℝ)⁻¹ - (N : ℝ)⁻¹)) -
          Real.log (N : ℝ) / (Nat.totient q0 : ℝ) - c) = _
    linarith [hsum_diff]
  have hcoef_nonneg : 0 ≤ 2 * (Real.log 4 + 4) := by
    have h4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hprod_le :
      (∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n) * ((N : ℝ)⁻¹ - y⁻¹) ≤
        (2 * (Real.log 4 + 4)) / y := by
    calc
      (∑ n ∈ Finset.Icc 1 N, liuLambda q0 chi n) * ((N : ℝ)⁻¹ - y⁻¹)
          ≤ (2 * (Real.log 4 + 4) * (N : ℝ)) * ((N : ℝ)⁻¹ - y⁻¹) :=
            mul_le_mul_of_nonneg_right hlam_sum_le hdiff_inv_nonneg
      _ = (2 * (Real.log 4 + 4)) * ((N : ℝ) * ((N : ℝ)⁻¹ - y⁻¹)) := by ring
      _ ≤ (2 * (Real.log 4 + 4)) * (1 / y) := mul_le_mul_of_nonneg_left hN_mul_inv hcoef_nonneg
      _ = (2 * (Real.log 4 + 4)) / y := by ring
  linarith [hrem_eq, hprod_le, hlog_term]

/-- **Hole 2 closed (`Lemma 46.1`, p. 547):** Explicit non-negative upper bound
on `(1, X0]` for `liuRemainder q0 chi c`. -/
theorem liuRemainder_head_le (q0 : ℕ) {chi : ℕ → ℝ}
    (hchi : ∀ n : ℕ, |chi n| ≤ 1) (c : ℝ) {X0 : ℝ} (hX0 : 1 ≤ X0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Ioc (1 : ℝ) X0, liuRemainder q0 chi c y ≤ M := by
  let N0 : ℕ := Nat.floor X0
  let M : ℝ := max 0 (2 * (Real.log 4 + 4) * (N0 : ℝ) + |c|)
  refine ⟨M, le_max_left _ _, ?_⟩
  intro y hy
  have hy1 : 1 < y := hy.1
  have hyX0 : y ≤ X0 := hy.2
  have hy_pos : 0 < y := by linarith
  have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1.le
  have hphi_nonneg : (0 : ℝ) ≤ (Nat.totient q0 : ℝ) := Nat.cast_nonneg _
  have hlog_term : 0 ≤ Real.log y / (Nat.totient q0 : ℝ) := div_nonneg hlog_nonneg hphi_nonneg
  have hfl_le : Nat.floor y ≤ N0 := Nat.floor_mono hyX0
  have hterm_le : ∀ n ∈ Finset.Icc 1 (Nat.floor y),
      liuLambda q0 chi n * ((n : ℝ)⁻¹ - y⁻¹) ≤ 2 * ArithmeticFunction.vonMangoldt n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_le_fl : n ≤ Nat.floor y := (Finset.mem_Icc.mp hn).2
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hfl_real : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy_pos.le
    have hn_le_y : (n : ℝ) ≤ y := (by exact_mod_cast hn_le_fl : (n : ℝ) ≤ (Nat.floor y : ℝ)).trans hfl_real
    have hdiff_nonneg : 0 ≤ (n : ℝ)⁻¹ - y⁻¹ := by
      rw [sub_nonneg]
      exact inv_anti₀ hn_real_pos hn_le_y
    have hdiff_le_one : (n : ℝ)⁻¹ - y⁻¹ ≤ 1 := by
      have hn_inv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
      have hy_inv : 0 ≤ y⁻¹ := inv_nonneg.mpr hy_pos.le
      linarith
    have hlam_nonneg : 0 ≤ liuLambda q0 chi n := liuLambda_nonneg hchi n
    calc
      liuLambda q0 chi n * ((n : ℝ)⁻¹ - y⁻¹)
          ≤ liuLambda q0 chi n * 1 := mul_le_mul_of_nonneg_left hdiff_le_one hlam_nonneg
      _ = liuLambda q0 chi n := mul_one _
      _ ≤ 2 * ArithmeticFunction.vonMangoldt n := liuLambda_le_two_vonMangoldt hchi n
  have hsum_le :
      (∑ n ∈ Finset.Icc 1 (Nat.floor y), liuLambda q0 chi n * ((n : ℝ)⁻¹ - y⁻¹)) ≤
        2 * (Real.log 4 + 4) * (N0 : ℝ) := by
    calc
      (∑ n ∈ Finset.Icc 1 (Nat.floor y), liuLambda q0 chi n * ((n : ℝ)⁻¹ - y⁻¹))
          ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor y), 2 * ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum hterm_le
      _ ≤ ∑ n ∈ Finset.Icc 1 N0, 2 * ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl_le) ?_
            intro n _ _
            exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg
      _ = 2 * ∑ n ∈ Finset.Icc 1 N0, ArithmeticFunction.vonMangoldt n := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((Real.log 4 + 4) * (N0 : ℝ)) :=
            mul_le_mul_of_nonneg_left sum_Icc_one_vonMangoldt_le (by norm_num)
      _ = 2 * (Real.log 4 + 4) * (N0 : ℝ) := by ring
  have hc_le : -c ≤ |c| := neg_le_abs c
  have hle_M : 2 * (Real.log 4 + 4) * (N0 : ℝ) + |c| ≤ M := le_max_right _ _
  have _hX0_unused : 1 ≤ X0 := hX0
  unfold liuRemainder
  linarith [hsum_le, hlog_term, hc_le, hle_M]

/-- **Hole 3 closed (`Prop 5.3`, p. 31):** From `b ≥ 3`, `B = log b ≥ 128`,
`D > 0`, `f * a ≥ 0`, `L = f * a * B⁴`, and `I0 = 10 f a B³ log(1 + 2 b²)`,
deduce both `D / 2 ≤ (1 - 4 / b²) * D` and `0 ≤ I0 ≤ 30 * L`. -/
theorem prop_5_3_index_and_rank_bounds {b B D f a L I0 : ℝ}
    (hb : 3 ≤ b) (hB_eq : B = Real.log b) (hB : 128 ≤ B)
    (hD : 0 < D) (hfa : 0 ≤ f * a) (hL_def : L = f * a * B ^ 4)
    (hI0_def : I0 = 10 * (f * a) * B ^ 3 * Real.log (1 + 2 * b ^ 2)) :
    D / 2 ≤ (1 - 4 / b ^ 2) * D ∧ 0 ≤ I0 ∧ I0 ≤ 30 * L := by
  have hb_pos : 0 < b := by linarith
  have hb2_pos : 0 < b ^ 2 := by positivity
  have h12 : (1 / 2 : ℝ) ≤ 1 - 4 / b ^ 2 := by
    have h4_le : 4 ≤ b ^ 2 / 2 := by nlinarith
    have hdiv : 4 / b ^ 2 ≤ 1 / 2 := (div_le_div_iff₀ hb2_pos (by norm_num)).mpr (by linarith)
    linarith
  have hrank : D / 2 ≤ (1 - 4 / b ^ 2) * D := by
    have h := mul_le_mul_of_nonneg_right h12 hD.le
    linarith
  have h1_le_arg : 1 ≤ 1 + 2 * b ^ 2 := by nlinarith
  have hlog_arg_nonneg : 0 ≤ Real.log (1 + 2 * b ^ 2) := Real.log_nonneg h1_le_arg
  have hB_pos : 0 < B := by linarith
  have hI0_nonneg : 0 ≤ I0 := by
    rw [hI0_def]
    positivity
  have harg_le_b3 : 1 + 2 * b ^ 2 ≤ b ^ 3 := by nlinarith
  have harg_pos : 0 < 1 + 2 * b ^ 2 := by linarith
  have hlog_le : Real.log (1 + 2 * b ^ 2) ≤ 3 * B := by
    have hl : Real.log (1 + 2 * b ^ 2) ≤ Real.log (b ^ 3) := Real.log_le_log harg_pos harg_le_b3
    have hpow : Real.log (b ^ 3) = (3 : ℕ) * Real.log b := Real.log_pow b 3
    rw [hpow] at hl
    norm_num at hl
    linarith [hB_eq]
  have hI0_le : I0 ≤ 30 * L := by
    have hB3_nonneg : 0 ≤ 10 * (f * a) * B ^ 3 := by positivity
    calc
      I0 = (10 * (f * a) * B ^ 3) * Real.log (1 + 2 * b ^ 2) := hI0_def
      _ ≤ (10 * (f * a) * B ^ 3) * (3 * B) := mul_le_mul_of_nonneg_left hlog_le hB3_nonneg
      _ = 30 * (f * a * B ^ 4) := by ring
      _ = 30 * L := by rw [hL_def]
  exact ⟨hrank, hI0_nonneg, hI0_le⟩

/-- **Hole 4 closed (`§45`, p. 546):** From `0 ≤ D`, `1 ≤ x1`, `128 ≤ b`,
`x1⁴ ≤ b`, and `0 ≤ s ≤ 4 D / b²`, deduce `s * (2 * x1² * b² + b) ≤ D * b`.
(Directly covers Liu's hypothesis `x1^{10^6} ≤ b` since `x1⁴ ≤ x1^{10^6}` for `x1 ≥ 1`.) -/
theorem section_45_short_vector_bound {D x1 b s : ℝ}
    (hD : 0 ≤ D) (hx1 : 1 ≤ x1) (hb : 128 ≤ b) (hx1_pow : x1 ^ 4 ≤ b)
    (hs_nonneg : 0 ≤ s) (hs_le : s ≤ 4 * D / b ^ 2) :
    s * (2 * x1 ^ 2 * b ^ 2 + b) ≤ D * b := by
  have hb_pos : 0 < b := by linarith
  have hb2_pos : 0 < b ^ 2 := by positivity
  have h8sq : (8 * x1 ^ 2) ^ 2 ≤ (b - 1) ^ 2 := by
    calc
      (8 * x1 ^ 2) ^ 2 = 64 * x1 ^ 4 := by ring
      _ ≤ 64 * b := by linarith
      _ ≤ (b - 1) ^ 2 := by nlinarith
  have h8_le : 8 * x1 ^ 2 ≤ b - 1 := by
    nlinarith
  have h4div : 4 / b ≤ 1 := by
    rw [div_le_one hb_pos]
    linarith
  have hinside : 8 * x1 ^ 2 + 4 / b ≤ b := by linarith
  have hmul_b2 : 8 * x1 ^ 2 * b ^ 2 + 4 * b ≤ b * b ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hinside hb2_pos.le
    have hl : (8 * x1 ^ 2 + 4 / b) * b ^ 2 = 8 * x1 ^ 2 * b ^ 2 + 4 * b := by
      field_simp [hb_pos.ne']
    linarith
  have _hx1_unused : 1 ≤ x1 := hx1
  have hterm_nonneg : 0 ≤ 2 * x1 ^ 2 * b ^ 2 + b := by positivity
  have hstep1 : s * (2 * x1 ^ 2 * b ^ 2 + b) ≤ (4 * D / b ^ 2) * (2 * x1 ^ 2 * b ^ 2 + b) :=
    mul_le_mul_of_nonneg_right hs_le hterm_nonneg
  have hstep2 : (4 * D / b ^ 2) * (2 * x1 ^ 2 * b ^ 2 + b) =
      D * ((8 * x1 ^ 2 * b ^ 2 + 4 * b) / b ^ 2) := by
    field_simp [hb2_pos.ne']
    ring
  have hstep3 : (8 * x1 ^ 2 * b ^ 2 + 4 * b) / b ^ 2 ≤ b := by
    rw [div_le_iff₀ hb2_pos]
    exact hmul_b2
  have _hs_nonneg_unused : 0 ≤ s := hs_nonneg
  calc
    s * (2 * x1 ^ 2 * b ^ 2 + b) ≤ (4 * D / b ^ 2) * (2 * x1 ^ 2 * b ^ 2 + b) := hstep1
    _ = D * ((8 * x1 ^ 2 * b ^ 2 + 4 * b) / b ^ 2) := hstep2
    _ ≤ D * b := mul_le_mul_of_nonneg_left hstep3 hD

/-- **Hole 5 closed (`Prop 46.2`, p. 548):** Three-lines interpolation exponent
bound `2 * κ * (1 - λ) - λ ≤ -5 * (β - 1 / 2) / 12` for
`κ = (β - 1 / 2) / 8` and `λ = (σ - 1 / 2) / (3 / 2)` when `1 / 2 < β ≤ σ ≤ 1`. -/
theorem prop_46_2_three_lines_exponent {β σ : ℝ}
    (hβ : 1 / 2 < β) (hσ_lo : β ≤ σ) (hσ_hi : σ ≤ 1) :
    let κ : ℝ := (β - 1 / 2) / 8
    let lam : ℝ := (σ - 1 / 2) / (3 / 2)
    2 * κ * (1 - lam) - lam ≤ -(5 * (β - 1 / 2) / 12) := by
  intro κ lam
  have hκ_nonneg : 0 ≤ κ := by dsimp [κ]; linarith
  have hlam_lo : (β - 1 / 2) / (3 / 2) ≤ lam := by
    dsimp [lam]
    linarith
  have hlam_nonneg : 0 ≤ lam := by
    dsimp [lam]
    linarith
  have h_one_minus : 1 - lam ≤ 1 := by linarith
  have h_first : 2 * κ * (1 - lam) ≤ (β - 1 / 2) / 4 := by
    have h1 : 2 * κ * (1 - lam) ≤ 2 * κ * 1 :=
      mul_le_mul_of_nonneg_left h_one_minus (by linarith)
    have h2 : 2 * κ * 1 = (β - 1 / 2) / 4 := by dsimp [κ]; ring
    linarith [h1, h2]
  have _hσ_hi : σ ≤ 1 := hσ_hi
  linarith [h_first, hlam_lo]

/-- **Hole 6 closed (`Prop 46.2`, p. 549):** If `∑_{d ∈ P} 1/d` diverges while
`∑_{d ∈ B} 1/d` converges, then some `d ∈ P` avoids `B`. -/
theorem prop_46_2_bad_prime_avoidance {P B : Set ℕ}
    (hP : ¬ Summable (fun d : P => ((d : ℕ) : ℝ)⁻¹))
    (hB : Summable (fun d : B => ((d : ℕ) : ℝ)⁻¹)) :
    ∃ d ∈ P, d ∉ B := by
  by_contra h_none
  have hPB : P ⊆ B := fun d hd => by
    by_contra hnb
    exact h_none ⟨d, hd, hnb⟩
  let g : ℕ → ℝ := fun n => (n : ℝ)⁻¹
  have hB_ind : Summable (B.indicator g) := summable_subtype_iff_indicator.mp hB
  have hP_ind : Summable (P.indicator g) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hB_ind
    · by_cases hn : n ∈ P
      · rw [Set.indicator_of_mem hn]
        dsimp [g]
        positivity
      · rw [Set.indicator_of_notMem hn]
    · by_cases hnP : n ∈ P
      · rw [Set.indicator_of_mem hnP, Set.indicator_of_mem (hPB hnP)]
      · rw [Set.indicator_of_notMem hnP]
        by_cases hnB : n ∈ B
        · rw [Set.indicator_of_mem hnB]
          dsimp [g]
          positivity
        · rw [Set.indicator_of_notMem hnB]
  exact hP (summable_subtype_iff_indicator.mpr hP_ind)

/-- Reduced concrete Liu spine package for `liuRemainder q0 chi c_sub`.
All elementary cutoff-step (`h_diff`), compact-head (`h_head`), rank (`hn_half`),
index (`hI0`), and §45 short-vector (`hsb`) obligations are eliminated automatically
by `liuRemainder_step_le`, `liuRemainder_head_le`, `prop_5_3_index_and_rank_bounds`,
and `section_45_short_vector_bound`. Only the deep Parts II–V geometric/automorphic
data and Part VI twisted zero-free box remain as fields. -/
structure ReducedLiuCoreHoles (q0 : ℕ) (chi : ℕ → ℕ → ℝ) (c_sub : ℕ → ℝ) : Type where
  hq0 : 0 < q0
  hchi : ∀ d n : ℕ, |chi d n| ≤ 1
  strip_witness :
    ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
      ∃ d : ℕ, ∃ ε φ X0 : ℝ,
        0 < ε ∧ ε < 1 / 100 ∧ -(1 / 2 : ℝ) + 6 * ε < β - 1 ∧
        0 ≤ φ ∧ 2 ≤ X0 ∧
        2 * (64 * φ + 3) + 2 * (Real.log 4 + 4) ≤ X0 ^ ((β - 1) - (-(1 / 2 : ℝ) + 6 * ε)) ∧
        (∀ y : ℝ, X0 ≤ y →
          ∃ (c delta s j_gamma j_Z D b_p A n_d m R f a u v R_q0_x1 R_1_x1 x1 : ℝ),
            3 ≤ b_p ∧ 128 ≤ Real.log b_p ∧ b_p ≤ f * a * (Real.log b_p) ^ 4 ∧ 0 < D ∧ 0 ≤ f * a ∧
            0 ≤ c + 2 * delta + s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma) + j_Z ∧
            j_Z ≤ D * (b_p + f * a * (Real.log b_p) ^ 4 - A) ∧
            j_gamma ≤ b_p ∧ 1 ≤ x1 ∧ x1 ^ 4 ≤ b_p ∧ 0 ≤ s ∧ s ≤ 4 * D / b_p ^ 2 ∧
            c ≤ n_d * (A - m * R + f * a * (Real.log b_p) ^ 4) ∧
            delta ≤ D * (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2)) ∧
            (1 - 4 / b_p ^ 2) * D ≤ n_d ∧ n_d ≤ D ∧
            0 ≤ A + f * a * (Real.log b_p) ^ 4 ∧
            R = a * v * (liuRemainder q0 (chi d) (c_sub d) (Nat.floor y : ℝ) - R_q0_x1) +
                a * u * R_1_x1 ∧
            0 < a ∧ 0 < v ∧ 0 < m ∧ 0 ≤ u ∧ u / v ≤ Real.log b_p ∧ f = φ * u ∧
            Real.log b_p ≤ 2 * (Nat.floor y : ℝ) ^ ε ∧
            Real.sqrt (Nat.floor y : ℝ) ≤ m ∧
            |R_q0_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ) ∧
            |R_1_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ)) ∧
        (∀ C : ℝ, 0 ≤ C →
          (∀ x > (1 : ℝ), 0 ≤ (-1 : ℝ) * (x * liuRemainder q0 (chi d) (c_sub d) x) * x ^ (-β) + C) →
          ∀ s : ℂ, β < s.re → |s.im| ≤ H0 → riemannZeta s ≠ 0)

/-- Compiles `ReducedLiuCoreHoles` directly into `PartVI_CutoffAndBoxClosure`,
closing `h_diff`, `h_head`, `hn_half`, `hI0_nonneg`, `hI0`, `hL_nonneg`, and `hsb`
using the six verified theorems in this module. -/
theorem part_vi_closure_of_reduced {q0 : ℕ} {chi : ℕ → ℕ → ℝ} {c_sub : ℕ → ℝ}
    (h : ReducedLiuCoreHoles q0 chi c_sub) :
    PartVI_CutoffAndBoxClosure (fun d x => liuRemainder q0 (chi d) (c_sub d) x) := by
  refine ⟨?_⟩
  intro β H0 hβ_gt hβ_lt hH0
  obtain ⟨d, ε, φ, X0, hε_pos, hε_top, hexp_lt, hφ, hX0_ge2, hdom, hint, hbox⟩ :=
    h.strip_witness β H0 hβ_gt hβ_lt hH0
  obtain ⟨M, hM_nonneg, hM_head⟩ :=
    liuRemainder_head_le q0 (h.hchi d) (c_sub d) (by linarith : 1 ≤ X0)
  let C_step : ℝ := 2 * (Real.log 4 + 4)
  have hC_step_nonneg : 0 ≤ C_step := by
    have h4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp [C_step]
    linarith
  refine ⟨d, ε, φ, X0, M, C_step, hε_pos, hε_top, hexp_lt, hφ, hX0_ge2, hM_nonneg,
    hC_step_nonneg, hdom, ?_, ?_, hM_head, hbox⟩
  · intro y hy
    obtain ⟨c, delta, s, j_gamma, j_Z, D, b_p, A, n_d, m, R, f, a, u, v, R_q0_x1, R_1_x1, x1,
      hb_ge3, hB_ge128, hb_le_L, hD_pos, hfa, hprod, hjZ, hjgam, hx1_ge1, hx1_pow, hs_nonneg, hs_le,
      hcov, hind, hnd_lo, hnd_hi, hAL, hR_eq, ha, hv, hm, hu_nonneg, huv, hf, hB_le, hm_le,
      haux1, haux2⟩ := hint y hy
    let B : ℝ := Real.log b_p
    let L : ℝ := f * a * B ^ 4
    let I0 : ℝ := 10 * (f * a) * B ^ 3 * Real.log (1 + 2 * b_p ^ 2)
    have hbL : b_p ≤ L := hb_le_L
    have hprop53 := prop_5_3_index_and_rank_bounds hb_ge3 rfl hB_ge128 hD_pos hfa rfl rfl
    have hn_half : D / 2 ≤ n_d := hprop53.1.trans hnd_lo
    have hI0_nonneg : 0 ≤ I0 := hprop53.2.1
    have hI0_le : I0 ≤ 30 * L := hprop53.2.2
    have hL_nonneg : 0 ≤ L := by
      dsimp [L, B]
      positivity
    have hb_ge128_real : 128 ≤ b_p := by
      have hb_pos : 0 < b_p := by linarith
      have hlog_lt : Real.log b_p ≤ b_p - 1 := Real.log_le_sub_one_of_pos hb_pos
      linarith
    have hsec45 : s * (2 * x1 ^ 2 * b_p ^ 2 + b_p) ≤ D * b_p :=
      section_45_short_vector_bound hD_pos.le hx1_ge1 hb_ge128_real hx1_pow hs_nonneg hs_le
    have hsb : s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma) ≤ D * b_p := by
      have hsub : 2 * x1 ^ 2 * b_p ^ 2 + j_gamma ≤ 2 * x1 ^ 2 * b_p ^ 2 + b_p := by linarith
      exact (mul_le_mul_of_nonneg_left hsub hs_nonneg).trans hsec45
    have hfl_ge2 : (2 : ℝ) ≤ (Nat.floor y : ℝ) := by
      exact_mod_cast Nat.le_floor (le_trans hX0_ge2 hy)
    exact ⟨⟨c, delta, s, 2 * x1 ^ 2 * b_p ^ 2, j_gamma, j_Z, D, b_p, L, A, n_d, m, R, I0,
      f, a, B, u, v, R_q0_x1, R_1_x1,
      hD_pos, hprod, hjZ, hsb, hbL, hcov, hind, hnd_hi, hAL, hn_half, hI0_nonneg,
      hI0_le, hL_nonneg, rfl, hB_ge128, hfa, hR_eq, ha, hv, hm, hu_nonneg, hφ, huv, hf,
      by linarith, hε_pos, hε_top, hB_le, hm_le, haux1, haux2⟩⟩
  · intro y hy
    exact liuRemainder_step_le h.hq0 (h.hchi d) (c_sub d) (le_trans hX0_ge2 hy)

/-- Master concrete Liu-Sernau endpoint: supplying `ReducedLiuCoreHoles` compiles
through `MainAssembly.RHClosurePatch.liuSpine` to Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_reduced_liu_spine {q0 : ℕ} {chi : ℕ → ℕ → ℝ} {c_sub : ℕ → ℝ}
    (h : ReducedLiuCoreHoles q0 chi c_sub) :
    RiemannHypothesis :=
  riemannHypothesis_of_patch
    (RHClosurePatch.liuSpine (fun d x => liuRemainder q0 (chi d) (c_sub d) x)
      (part_vi_closure_of_reduced h))

end RHAssembly.PartVI
