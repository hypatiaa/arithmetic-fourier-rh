import PartVIProp46_2_Theta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proposition 46.2 — Mellin Bridge, `K(s)` Strip Bounds, and Three-Lines Lower Bound

Implements the analytic continuation, vertical-line bounds, and Hadamard three-lines
lower bound (`zero_in_box_implies_J_gt`) for `PartVIProp46_2_Theta`.

Mathematical source: Baiying Liu (`arXiv:2611.38136v1`, §46.2 p. 548) and
Montgomery–Vaughan (`[52]`, Thm 10.6), phrased unconditionally via
`Complex.PhragmenLindelof.vertical_strip` and compactness of `[β, 1] × [-H0, H0]`.

Prepared for `saphir` (Vision seat).
-/

noncomputable section

namespace RHAssembly.PartVI.Prop46_2

open Complex Real MeasureTheory Set Finset Filter Topology ArithmeticFunction DirichletCharacter
open scoped Classical

/-! ### 1. Continuity, Local Integrability, and Exponential Tail of Cut `liuTheta` -/

private lemma liuTheta_term_norm_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : c ≤ y) (n : ℕ) :
    ‖if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
      Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)‖ ≤
      (if n = 0 then 0 else max (1 / c ^ 2) (1 / c ^ 3) / (n : ℝ) ^ 2) := by
  have hy0 : 0 < y := lt_of_lt_of_le hc hy
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) * y)]
    have hexp : ‖Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)‖ =
        Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by
      rw [show (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) =
          (((-Real.pi * ((n : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
    rw [hexp]
    set x : ℝ := (n : ℝ) * y
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hx_ge : (n : ℝ) * c ≤ x := mul_le_mul_of_nonneg_left hy hn_pos.le
    have hx_pos : 0 < x := mul_pos hn_pos hy0
    have hexp_ge : 1 + Real.pi * x ^ 2 + (Real.pi * x ^ 2) ^ 2 / 2 ≤ Real.exp (Real.pi * x ^ 2) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.pi * x ^ 2) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
      exact h
    have hterm_bd : x ^ j * Real.exp (-Real.pi * x ^ 2) ≤ max (1 / c ^ 2) (1 / c ^ 3) / (n : ℝ) ^ 2 := by
      rw [show -Real.pi * x ^ 2 = -(Real.pi * x ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · have hlow : x ^ 2 ≤ Real.exp (Real.pi * x ^ 2) := by
          have h1 : x ^ 2 ≤ Real.pi * x ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg x) (by linarith [Real.two_le_pi])
          linarith [show 0 ≤ 1 + (Real.pi * x ^ 2) ^ 2 / 2 by positivity]
        calc
          x ^ 0 / Real.exp (Real.pi * x ^ 2) = 1 / Real.exp (Real.pi * x ^ 2) := by simp
          _ ≤ 1 / x ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hx_pos) hlow
          _ ≤ 1 / ((n : ℝ) * c) ^ 2 :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hx_ge 2)
          _ = (1 / c ^ 2) / (n : ℝ) ^ 2 := by ring
          _ ≤ max (1 / c ^ 2) (1 / c ^ 3) / (n : ℝ) ^ 2 := by gcongr; exact le_max_left _ _
      · have hpi4 : (1 : ℝ) ≤ Real.pi ^ 2 / 2 := by nlinarith [Real.two_le_pi]
        have hlow : x ^ 4 ≤ Real.exp (Real.pi * x ^ 2) := by
          have h1 : x ^ 4 ≤ (Real.pi * x ^ 2) ^ 2 / 2 := by
            calc
              x ^ 4 = 1 * x ^ 4 := (one_mul _).symm
              _ ≤ (Real.pi ^ 2 / 2) * x ^ 4 := mul_le_mul_of_nonneg_right hpi4 (by positivity)
              _ = (Real.pi * x ^ 2) ^ 2 / 2 := by ring
          linarith [show 0 ≤ 1 + Real.pi * x ^ 2 by positivity]
        have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
          simpa [pow_succ] using mul_le_mul_of_nonneg_left hn1 (pow_nonneg hn_pos.le 2)
        calc
          x ^ 1 / Real.exp (Real.pi * x ^ 2) = x / Real.exp (Real.pi * x ^ 2) := by rw [pow_one]
          _ ≤ x / x ^ 4 := div_le_div_of_nonneg_left hx_pos.le (by positivity) hlow
          _ = 1 / x ^ 3 := by field_simp [hx_pos.ne']
          _ ≤ 1 / ((n : ℝ) * c) ^ 3 :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hx_ge 3)
          _ = (1 / c ^ 3) / (n : ℝ) ^ 3 := by ring
          _ ≤ (1 / c ^ 3) / (n : ℝ) ^ 2 := by gcongr
          _ ≤ max (1 / c ^ 2) (1 / c ^ 3) / (n : ℝ) ^ 2 := by gcongr; exact le_max_right _ _
    calc
      ‖a n‖ * x ^ j * Real.exp (-Real.pi * x ^ 2)
          ≤ 1 * x ^ j * Real.exp (-Real.pi * x ^ 2) := by gcongr; exact ha n
      _ = x ^ j * Real.exp (-Real.pi * x ^ 2) := by ring
      _ ≤ max (1 / c ^ 2) (1 / c ^ 3) / (n : ℝ) ^ 2 := hterm_bd

private lemma summable_liuTheta_terms' {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (j : ℕ) (hj : j ≤ 1)
    {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ =>
      if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
        Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) := by
  let M : ℝ := max (1 / y ^ 2) (1 / y ^ 3)
  have hu : Summable fun n : ℕ => if n = 0 then 0 else M / (n : ℝ) ^ 2 := by
    have hs : Summable fun n : ℕ => M * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left M
    refine hs.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    split_ifs with hn
    · positivity
    · rw [mul_one_div]
  exact Summable.of_norm_bounded hu fun n => liuTheta_term_norm_le ha hj hy le_rfl n

lemma continuousOn_liuTheta_Ici {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    ContinuousOn (liuTheta a j) (Set.Ici c) := by
  let term : ℕ → ℝ → ℂ := fun n y =>
    if n = 0 then 0 else a n * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
      Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)
  let M : ℝ := max (1 / c ^ 2) (1 / c ^ 3)
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else M / (n : ℝ) ^ 2
  have hu : Summable u := by
    have hs : Summable fun n : ℕ => M * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left M
    refine hs.of_nonneg_of_le (fun n => by dsimp [u]; split_ifs <;> positivity) (fun n => ?_)
    dsimp [u]
    split_ifs with hn
    · positivity
    · rw [mul_one_div]
  have hcont_t : ∀ n : ℕ, ContinuousOn (term n) (Set.Ici c) := by
    intro n
    by_cases hn : n = 0
    · simp [term, hn]; exact continuousOn_const
    · refine Continuous.continuousOn ?_
      simp only [term, hn, ↓reduceIte]
      fun_prop
  have hsum_cont : ContinuousOn (fun y => ∑' n : ℕ, term n y) (Set.Ici c) :=
    continuousOn_tsum hcont_t hu fun n y hy => liuTheta_term_norm_le ha hj hc hy n
  have hpow_cont : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (1 / 2 : ℂ)) (Set.Ici c) := by
    refine ContinuousOn.cpow continuous_ofReal.continuousOn continuousOn_const fun y hy => ?_
    exact Complex.ofReal_mem_slitPlane.2 (lt_of_lt_of_le hc hy)
  refine (hpow_cont.mul hsum_cont).congr fun y hy => ?_
  have hy0 : 0 < y := lt_of_lt_of_le hc hy
  simp [liuTheta, hy0, term]

lemma continuousOn_liuTheta {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1) :
    ContinuousOn (liuTheta a j) (Set.Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro y hy
  have hy0 : 0 < y := Set.mem_Ioi.mp hy
  have hy2 : 0 < y / 2 := half_pos hy0
  have hmem : Set.Ici (y / 2) ∈ 𝓝 y := Ici_mem_nhds (by linarith)
  exact ((continuousOn_liuTheta_Ici ha hj hy2).continuousWithinAt (Set.mem_Ici.mpr (by linarith))).continuousAt hmem

lemma locallyIntegrableOn_liuTheta_Ioi {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1) :
    LocallyIntegrableOn (liuTheta a j) (Set.Ioi 0) :=
  (continuousOn_liuTheta ha hj).locallyIntegrableOn measurableSet_Ioi

private lemma locallyIntegrableOn_indicator_liuTheta_Ioi {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {j : ℕ} (hj : j ≤ 1) {c : ℝ} :
    LocallyIntegrableOn ((Set.Ioi c).indicator (liuTheta a j)) (Set.Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  refine ⟨Set.Icc (x / 2) (x + 1), nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  have hsub : Set.Icc (x / 2) (x + 1) ⊆ Set.Ioi 0 := fun t ht => by
    have ht1 : x / 2 ≤ t := (Set.mem_Icc.mp ht).1
    exact Set.mem_Ioi.mpr (by linarith)
  have hint : IntegrableOn (liuTheta a j) (Set.Icc (x / 2) (x + 1)) :=
    ((continuousOn_liuTheta ha hj).mono hsub).integrableOn_Icc
  exact hint.indicator measurableSet_Ioi

lemma liuTheta_isBigO_exp_neg {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1) :
    liuTheta a j =O[atTop] fun y => Real.exp (-y) := by
  have hlim : Tendsto (fun y : ℝ => 4 * y ^ (3 / 2 : ℝ) * Real.exp (-(Real.pi * y ^ 2 / 2 - y))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ => y ^ (2 : ℕ) * Real.exp (-y)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    refine squeeze_zero_norm' ?_ (by simpa using h0.const_mul 4)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hquad : y ≤ Real.pi * y ^ 2 / 2 - y := by nlinarith
    have hexp : Real.exp (-(Real.pi * y ^ 2 / 2 - y)) ≤ Real.exp (-y) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrpow : y ^ (3 / 2 : ℝ) ≤ y ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast y 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      4 * y ^ (3 / 2 : ℝ) * Real.exp (-(Real.pi * y ^ 2 / 2 - y))
          = 4 * (y ^ (3 / 2 : ℝ) * Real.exp (-(Real.pi * y ^ 2 / 2 - y))) := mul_assoc _ _ _
      _ ≤ 4 * (y ^ (2 : ℕ) * Real.exp (-y)) := by gcongr
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 M)] with y hy
  have hy1 : 1 ≤ y := (le_max_left 1 M).trans hy
  have hyM : M ≤ y := (le_max_right 1 M).trans hy
  have h1 := hM y hyM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have hdec := liuTheta_pos_re_decay ha hj hy1
  rw [Real.norm_of_nonneg (Real.exp_pos (-y)).le, one_mul]
  calc
    ‖liuTheta a j y‖ ≤ 4 * y ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * y ^ 2 / 2) := hdec
    _ = (4 * y ^ (3 / 2 : ℝ) * Real.exp (-(Real.pi * y ^ 2 / 2 - y))) * Real.exp (-y) := by
          rw [mul_assoc (4 * y ^ (3 / 2 : ℝ)), ← Real.exp_add,
            show -(Real.pi * y ^ 2 / 2 - y) + -y = -Real.pi * y ^ 2 / 2 by ring]
    _ ≤ 1 * Real.exp (-y) := by gcongr
    _ = Real.exp (-y) := one_mul _

lemma liuTheta_isBigO_zero {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1) :
    liuTheta a j =O[𝓝[>] 0] fun y => y ^ (-(1 / 2 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [inter_mem self_mem_nhdsWithin (Ioo_mem_nhdsGT zero_lt_one)] with y ⟨_, hy0, hy1⟩
  rw [Real.norm_of_nonneg (by positivity), ← neg_div]
  exact liuTheta_small_y_bound ha hj hy0 hy1.le

lemma mellinConvergent_indicator_liuTheta {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    {c : ℝ} (hc : 0 < c) (s : ℂ) :
    MellinConvergent ((Set.Ioi c).indicator (liuTheta a j)) s := by
  refine mellinConvergent_of_isBigO_rpow_exp (a := 1) (b := s.re - 1) one_pos
    (locallyIntegrableOn_indicator_liuTheta_Ioi ha hj) ?_ ?_ (sub_one_lt s.re)
  · refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans
      (by simpa only [neg_one_mul] using liuTheta_isBigO_exp_neg ha hj)
    filter_upwards [eventually_ge_atTop c] with y _
    by_cases hcy : c < y <;> simp [hcy]
  · refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [inter_mem self_mem_nhdsWithin (Ioo_mem_nhdsGT hc)] with y ⟨_, _, hyc⟩
    simp [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt_of_gt hyc))]

lemma differentiable_mellin_indicator_liuTheta {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {j : ℕ} (hj : j ≤ 1) {c : ℝ} (hc : 0 < c) :
    Differentiable ℂ (mellin ((Set.Ioi c).indicator (liuTheta a j))) := by
  intro s
  refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := s.re - 1) one_pos
    (locallyIntegrableOn_indicator_liuTheta_Ioi ha hj) ?_ ?_ (sub_one_lt s.re)
  · refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans
      (by simpa only [neg_one_mul] using liuTheta_isBigO_exp_neg ha hj)
    filter_upwards [eventually_ge_atTop c] with y _
    by_cases hcy : c < y <;> simp [hcy]
  · refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [inter_mem self_mem_nhdsWithin (Ioo_mem_nhdsGT hc)] with y ⟨_, _, hyc⟩
    simp [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt_of_gt hyc))]

lemma liuTheta_integrand_eq_mellin (a : ℕ → ℂ) (j : ℕ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    liuTheta a j y * (y : ℂ) ^ (s - 1 / 2) * (y⁻¹ : ℂ) =
      (y : ℂ) ^ ((s - 1 / 2) - 1) * liuTheta a j y := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  calc
    liuTheta a j y * (y : ℂ) ^ (s - 1 / 2) * (y⁻¹ : ℂ)
        = (y : ℂ) ^ (s - 1 / 2) * (y : ℂ) ^ (-1 : ℂ) * liuTheta a j y := by
            rw [Complex.cpow_neg_one]; ring
    _ = (y : ℂ) ^ ((s - 1 / 2) + (-1 : ℂ)) * liuTheta a j y := by
            rw [← Complex.cpow_add _ _ hyc]
    _ = (y : ℂ) ^ ((s - 1 / 2) - 1) * liuTheta a j y := by
            congr 2

/-! ### 2. Mellin Formula on `Re s > 1` and Analytic Continuation of `liuGamma j s * L(s, ψ)` -/

private lemma LSeriesSummable_of_bounded {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable a s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => ha n) hs

lemma mellin_liuTheta_eq_LSeries {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (liuTheta a j) (s - 1 / 2) ∧
      ∫ y in Set.Ioi (0 : ℝ), liuTheta a j y * (y : ℂ) ^ (s - 1 / 2) * (y⁻¹ : ℂ) =
        liuGamma j s * LSeries a s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hs_mhalf : (1 / 2 : ℝ) < (s - 1 / 2).re := by
    rw [Complex.sub_re]; norm_num; linarith
  have hconv : MellinConvergent (liuTheta a j) (s - 1 / 2) :=
    mellinConvergent_of_isBigO_rpow_exp one_pos (locallyIntegrableOn_liuTheta_Ioi ha hj)
      (by simpa only [neg_one_mul] using liuTheta_isBigO_exp_neg ha hj)
      (liuTheta_isBigO_zero ha hj) hs_mhalf
  refine ⟨hconv, ?_⟩
  have hsum_s : Summable fun n : ℕ => ‖a n‖ / |(n : ℝ)| ^ s.re := by
    refine ((LSeriesSummable_of_bounded ha hs).norm).congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn, zero_rpow (by linarith : s.re ≠ 0)]
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, norm_div, abs_of_nonneg hnpos.le]
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
  have h_eq : Set.EqOn
      (fun y : ℝ => liuTheta a j y * (y : ℂ) ^ (s - 1 / 2) * (y⁻¹ : ℂ))
      (fun y : ℝ => (y : ℂ) ^ ((s - 1 / 2) - 1) * liuTheta a j y) (Set.Ioi 0) :=
    fun y hy => liuTheta_integrand_eq_mellin a j s hy
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · let F0 : ℝ → ℂ := fun t => ∑' n : ℕ, if (n : ℝ) = 0 then 0 else a n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)
    have hF0 : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasSum (fun n : ℕ => if (n : ℝ) = 0 then (0 : ℂ) else a n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) (F0 t) := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      have hs_sq : Summable fun n : ℕ =>
          if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * Real.sqrt t : ℝ) : ℂ) ^ 0 *
            Complex.exp (-Real.pi * (((n : ℝ) * Real.sqrt t : ℝ) : ℂ) ^ 2) :=
        summable_liuTheta_terms' ha 0 (by norm_num) (Real.sqrt_pos.mpr ht)
      refine (hs_sq.congr fun n => ?_).hasSum
      by_cases hn : n = 0
      · simp [hn]
      · have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hsq_c : (((n : ℝ) * Real.sqrt t : ℝ) : ℂ) ^ 2 = (n : ℂ) ^ 2 * (t : ℂ) := by
          rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt ht.le]
          push_cast; ring
        simp only [hn, hn_r, ↓reduceIte, pow_zero, mul_one, Complex.ofReal_exp, hsq_c]
        congr 2; push_cast; ring
    have hmel := hasSum_mellin_pi_mul_sq (a := a) (r := fun n : ℕ => (n : ℝ)) (F := F0)
      (by linarith : 0 < s.re) hF0 hsum_s
    have h_tsum_L : (∑' n : ℕ, Complex.Gammaℝ s * a n / |(n : ℝ)| ^ s) =
        Complex.Gammaℝ s * LSeries a s := by
      rw [LSeries, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [LSeries.term, hn, zero_cpow hs0]
      · simp only [LSeries.term, hn, ↓reduceIte, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        rw [Complex.ofReal_natCast]
        ring
    have hm_eq : (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ ((s - 1 / 2) - 1) * liuTheta a 0 y) =
        mellin (fun y : ℝ => F0 (y ^ (2 : ℝ))) s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [Set.mem_Ioi] at hy
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      unfold liuTheta
      simp only [hy, ↓reduceIte, pow_zero, mul_one, smul_eq_mul]
      have hcp : (y : ℂ) ^ ((s - 1 / 2) - 1) * (y : ℂ) ^ (1 / 2 : ℂ) = (y : ℂ) ^ (s - 1) := by
        rw [← Complex.cpow_add _ _ hyc]; congr 1; ring
      rw [← mul_assoc, hcp]
      congr 1
      dsimp only [F0]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        simp only [hn, hn_r, ↓reduceIte, Complex.ofReal_exp, Real.rpow_two]
        congr 2; push_cast; ring
    rw [hm_eq, mellin_comp_rpow F0 s 2]
    have hm_s : mellin F0 (s / (2 : ℝ)) = Complex.Gammaℝ s * LSeries a s := by
      rw [Complex.ofReal_ofNat, ← hmel.tsum_eq, h_tsum_L]
    rw [hm_s, liuGamma, Nat.cast_zero, add_zero, real_smul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    norm_num; ring
  · let F1 : ℝ → ℂ := fun t => ∑' n : ℕ, a n * (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)
    have hF1 : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasSum (fun n : ℕ => a n * (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) (F1 t) := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      have hs_sq : Summable fun n : ℕ =>
          if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * Real.sqrt t : ℝ) : ℂ) ^ 1 *
            Complex.exp (-Real.pi * (((n : ℝ) * Real.sqrt t : ℝ) : ℂ) ^ 2) :=
        summable_liuTheta_terms' ha 1 le_rfl (Real.sqrt_pos.mpr ht)
      have hs1 := hs_sq.mul_left ((Real.sqrt t : ℂ)⁻¹)
      refine (hs1.congr fun n => ?_).hasSum
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, pow_one, Complex.ofReal_exp]
        have hst_ne : (Real.sqrt t : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
        have harg : (-Real.pi * (((n : ℝ) * Real.sqrt t : ℝ) : ℂ) ^ 2) =
            (((-Real.pi * (n : ℝ) ^ 2 * t : ℝ) : ℂ)) := by
          rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt ht.le]
          push_cast; ring
        rw [harg]
        push_cast
        field_simp [hst_ne]
    have hmel := hasSum_mellin_pi_mul_sq' (a := a) (r := fun n : ℕ => (n : ℝ)) (F := F1)
      (by linarith : 0 < s.re) hF1 hsum_s
    have h_tsum_L : (∑' n : ℕ, Complex.Gammaℝ (s + 1) * a n * SignType.sign (n : ℝ) / |(n : ℝ)| ^ s) =
        Complex.Gammaℝ (s + 1) * LSeries a s := by
      rw [LSeries, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [LSeries.term, hn, zero_cpow hs0]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        simp only [LSeries.term, hn, ↓reduceIte, sign_pos hn_pos, SignType.coe_one,
          abs_of_nonneg hn_pos.le]
        rw [Complex.ofReal_natCast]
        ring
    have hm_eq : (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ ((s - 1 / 2) - 1) * liuTheta a 1 y) =
        mellin (fun y : ℝ => F1 (y ^ (2 : ℝ))) (s + 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [Set.mem_Ioi] at hy
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      unfold liuTheta
      simp only [hy, ↓reduceIte, pow_one, smul_eq_mul]
      have hcp : (y : ℂ) ^ ((s - 1 / 2) - 1) * ((y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ)) =
          (y : ℂ) ^ ((s + 1) - 1) := by
        calc
          (y : ℂ) ^ ((s - 1 / 2) - 1) * ((y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ))
              = (y : ℂ) ^ ((s - 1 / 2) - 1) * (y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ) ^ (1 : ℂ) := by
                  rw [Complex.cpow_one]; ring
          _ = (y : ℂ) ^ ((s - 1 / 2) - 1 + 1 / 2 + 1) := by
                rw [← Complex.cpow_add _ _ hyc, ← Complex.cpow_add _ _ hyc]
          _ = (y : ℂ) ^ ((s + 1) - 1) := by congr 1; ring
      have htsum_y : (∑' n : ℕ, if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * y : ℝ) : ℂ) *
          Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)) = (y : ℂ) * F1 (y ^ (2 : ℝ)) := by
        dsimp only [F1]
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte, Complex.ofReal_exp, Real.rpow_two]
          push_cast; ring
      calc
        (y : ℂ) ^ ((s - 1 / 2) - 1) *
            ((y : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℕ, if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * y : ℝ) : ℂ) *
              Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2))
            = (y : ℂ) ^ ((s - 1 / 2) - 1) * ((y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ) * F1 (y ^ (2 : ℝ))) := by
                rw [htsum_y, mul_assoc ((y : ℂ) ^ (1 / 2 : ℂ))]
        _ = ((y : ℂ) ^ ((s - 1 / 2) - 1) * ((y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ))) * F1 (y ^ (2 : ℝ)) := by
                ring
        _ = (y : ℂ) ^ ((s + 1) - 1) * F1 (y ^ (2 : ℝ)) := by rw [hcp]
    rw [hm_eq, mellin_comp_rpow F1 (s + 1) 2]
    have hm_s1 : mellin F1 ((s + 1) / (2 : ℝ)) = Complex.Gammaℝ (s + 1) * LSeries a s := by
      rw [Complex.ofReal_ofNat, ← hmel.tsum_eq, h_tsum_L]
    rw [hm_s1, liuGamma, Nat.cast_one, real_smul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    norm_num; ring

private lemma setIntegral_Ioi_eq_mellin_indicator (a : ℕ → ℂ) (j : ℕ) {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    (∫ y in Set.Ioi c, liuTheta a j y * (y : ℂ) ^ w * (y⁻¹ : ℂ)) =
      mellin ((Set.Ioi c).indicator (liuTheta a j)) w := by
  have hsub : Set.Ioi c ⊆ Set.Ioi (0 : ℝ) := fun y hy => lt_of_le_of_lt hc hy
  rw [mellin]
  have hind : (fun y : ℝ => (y : ℂ) ^ (w - 1) • (Set.Ioi c).indicator (liuTheta a j) y) =
      (Set.Ioi c).indicator (fun y : ℝ => (y : ℂ) ^ (w - 1) * liuTheta a j y) := by
    ext y
    by_cases hy : y ∈ Set.Ioi c <;> simp [hy, smul_eq_mul]
  rw [hind, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := hsub hy
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  rw [Complex.cpow_sub _ _ hyc, Complex.cpow_one, div_eq_mul_inv]
  ring

private lemma differentiableAt_liuGamma (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (liuGamma j) s := by
  have hre : 0 < ((s + (j : ℂ)) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]
    linarith [show (0 : ℝ) ≤ j by positivity]
  have h_no_pole : ∀ m : ℕ, (s + (j : ℂ)) / 2 ≠ -m := by
    intro m hm
    have := congrArg Complex.re hm
    rw [Complex.neg_re, Complex.natCast_re] at this
    linarith [show (0 : ℝ) ≤ m by positivity]
  have hgam : DifferentiableAt ℂ Complex.Gamma ((s + (j : ℂ)) / 2) :=
    Complex.differentiableAt_Gamma _ h_no_pole
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) (s + (j : ℂ)) :=
    DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2) (Or.inl hpi)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) (s + (j : ℂ)) :=
    hgam.comp (s + (j : ℂ)) (differentiableAt_id.div_const 2)
  have hgR : DifferentiableAt ℂ (fun z : ℂ => ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) / 2)
      (s + (j : ℂ)) := (h1.mul h2).div_const 2
  have hcomp := hgR.comp s (differentiableAt_id.add_const (j : ℂ))
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  unfold liuGamma Complex.Gammaℝ
  rfl

lemma liuGamma_mul_LFunction_eq_split {Q : ℕ} [NeZero Q] (hQ : 1 < Q)
    {ψ : DirichletCharacter ℂ Q} (hψ : ψ.IsPrimitive) {s : ℂ} (hs : 0 < s.re) :
    let j := if ψ.Even then 0 else 1
    liuGamma j s * DirichletCharacter.LFunction ψ s =
      (∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
        liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (s - 1 / 2) * (y⁻¹ : ℂ)) +
      DirichletCharacter.rootNumber ψ * (Q : ℂ) ^ (1 / 2 - s) *
        (∫ u in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
          liuTheta (fun n => ψ⁻¹ n) j u * (u : ℂ) ^ (1 / 2 - s) * (u⁻¹ : ℂ)) := by
  intro j
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  set c : ℝ := (Q : ℝ) ^ (-1 / 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hj : j ≤ 1 := by dsimp [j]; split_ifs <;> norm_num
  have hψ_bd : ∀ n : ℕ, ‖ψ n‖ ≤ 1 := fun n => ψ.norm_le_one n
  have hψi_bd : ∀ n : ℕ, ‖ψ⁻¹ n‖ ≤ 1 := fun n => ψ⁻¹.norm_le_one n
  have hψ_ne1 : ψ ≠ 1 := by
    intro h1
    have hc_cond := hψ
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hc_cond
    omega
  have hQc_inv : ((Q : ℝ) * c)⁻¹ = c := by
    have h1 : (Q : ℝ) * c = (Q : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [c]
      conv_lhs => lhs; rw [← Real.rpow_one (Q : ℝ)]
      rw [← Real.rpow_add hQ_pos]
      congr 1; norm_num
    rw [h1, ← Real.rpow_neg hQ_pos.le]
    simp [c, div_eq_mul_inv]
  have heq_gt : ∀ z : ℂ, 1 < z.re →
      liuGamma j z * DirichletCharacter.LFunction ψ z =
        mellin ((Set.Ioi c).indicator (liuTheta (fun n => ψ n) j)) (z - 1 / 2) +
        DirichletCharacter.rootNumber ψ * (Q : ℂ) ^ (1 / 2 - z) *
          mellin ((Set.Ioi c).indicator (liuTheta (fun n => ψ⁻¹ n) j)) (1 / 2 - z) := by
    intro z hz
    obtain ⟨hconv, hmel⟩ := mellin_liuTheta_eq_LSeries hψ_bd hj hz
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hz, ← hmel]
    have hconv_i : IntegrableOn (fun y => liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ))
        (Set.Ioi 0) := by
      refine hconv.congr_fun (fun y hy => (liuTheta_integrand_eq_mellin _ j z hy).symm) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi hc_pos.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hconv_i.mono_set Set.Ioc_subset_Ioi_self)
        (hconv_i.mono_set (Set.Ioi_subset_Ioi hc_pos.le)), add_comm]
    congr 1
    · exact setIntegral_Ioi_eq_mellin_indicator _ j hc_pos.le (z - 1 / 2)
    · rw [integral_Ioc_eq_integral_Ioo]
      have hsub0 : Set.Ioo 0 c ⊆ Set.Ioi 0 := Set.Ioo_subset_Ioi_self
      have h_ioo_eq : (∫ y in Set.Ioo 0 c, liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)) =
          mellin ((Set.Ioo 0 c).indicator (liuTheta (fun n => ψ n) j)) (z - 1 / 2) := by
        rw [mellin]
        have hind : (fun y : ℝ => (y : ℂ) ^ ((z - 1 / 2) - 1) • (Set.Ioo 0 c).indicator (liuTheta (fun n => ψ n) j) y) =
            (Set.Ioo 0 c).indicator (fun y : ℝ => (y : ℂ) ^ ((z - 1 / 2) - 1) * liuTheta (fun n => ψ n) j y) := by
          ext y; by_cases hy : y ∈ Set.Ioo 0 c <;> simp [hy, smul_eq_mul]
        rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub0]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        exact liuTheta_integrand_eq_mellin _ j z hy.1
      have h_fun_eq : Set.EqOn
          ((Set.Ioo 0 c).indicator (liuTheta (fun n => ψ n) j))
          (fun y : ℝ => DirichletCharacter.rootNumber ψ *
            (Set.Ioi c).indicator (liuTheta (fun n => ψ⁻¹ n) j) (((Q : ℝ) * y)⁻¹))
          (Set.Ioi 0) := by
        intro y hy
        rw [Set.mem_Ioi] at hy
        by_cases hyc : y < c
        · have hinv_gt : c < ((Q : ℝ) * y)⁻¹ := by
            rw [← hQc_inv]
            exact inv_strictAnti₀ (mul_pos hQ_pos hy) (mul_lt_mul_of_pos_left hyc hQ_pos)
          dsimp only
          simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioi, hy, hyc, hinv_gt, and_self,
            ↓reduceIte]
          have hfeq := liuTheta_functional_equation hQ hψ hy
          dsimp only at hfeq
          simpa only [one_div] using hfeq
        · have hinv_le : ((Q : ℝ) * y)⁻¹ ≤ c := by
            rw [← hQc_inv]
            exact inv_anti₀ (mul_pos hQ_pos hc_pos) (mul_le_mul_of_nonneg_left (not_lt.mp hyc) hQ_pos.le)
          dsimp only
          simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioi, hyc, and_false,
            not_lt.mpr hinv_le, ↓reduceIte, mul_zero]
      have hmel_congr : mellin ((Set.Ioo 0 c).indicator (liuTheta (fun n => ψ n) j)) (z - 1 / 2) =
          mellin (fun y : ℝ => DirichletCharacter.rootNumber ψ •
            (Set.Ioi c).indicator (liuTheta (fun n => ψ⁻¹ n) j) (((Q : ℝ) * y)⁻¹)) (z - 1 / 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        simp only [smul_eq_mul, h_fun_eq hy]
      rw [h_ioo_eq, hmel_congr, mellin_const_smul,
        mellin_comp_mul_left (fun t => (Set.Ioi c).indicator (liuTheta (fun n => ψ⁻¹ n) j) t⁻¹)
          (z - 1 / 2) hQ_pos,
        mellin_comp_inv]
      simp only [smul_eq_mul, neg_sub, Complex.ofReal_natCast]
      ring
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hU_conv : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have h2U : (2 : ℂ) ∈ U := by simp [U]
  have h_lhs_an : AnalyticOnNhd ℂ (fun z => liuGamma j z * DirichletCharacter.LFunction ψ z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    exact ((differentiableAt_liuGamma j hz).mul ((DirichletCharacter.differentiable_LFunction hψ_ne1) z)).differentiableWithinAt
  have h_rhs_an : AnalyticOnNhd ℂ (fun z =>
      mellin ((Set.Ioi c).indicator (liuTheta (fun n => ψ n) j)) (z - 1 / 2) +
      DirichletCharacter.rootNumber ψ * (Q : ℂ) ^ (1 / 2 - z) *
        mellin ((Set.Ioi c).indicator (liuTheta (fun n => ψ⁻¹ n) j)) (1 / 2 - z)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) hU_open
    have d1 := (differentiable_mellin_indicator_liuTheta hψ_bd hj hc_pos (z - 1 / 2)).comp z
      (differentiableAt_id.sub_const (1 / 2 : ℂ))
    have d2 := (differentiable_mellin_indicator_liuTheta hψi_bd hj hc_pos (1 / 2 - z)).comp z
      (differentiableAt_const (1 / 2 : ℂ) |>.sub differentiableAt_id)
    have dQ : DifferentiableAt ℂ (fun w : ℂ => (Q : ℂ) ^ (1 / 2 - w)) z :=
      ((differentiableAt_const (1 / 2 : ℂ) |>.sub differentiableAt_id).const_cpow (Or.inl hQ_ne))
    exact (d1.add ((differentiableAt_const _ |>.mul dQ).mul d2)).differentiableWithinAt
  have h_ev : (fun z => liuGamma j z * DirichletCharacter.LFunction ψ z) =ᶠ[𝓝 (2 : ℂ)]
      (fun z =>
        mellin ((Set.Ioi c).indicator (liuTheta (fun n => ψ n) j)) (z - 1 / 2) +
        DirichletCharacter.rootNumber ψ * (Q : ℂ) ^ (1 / 2 - z) *
          mellin ((Set.Ioi c).indicator (liuTheta (fun n => ψ⁻¹ n) j)) (1 / 2 - z)) := by
    refine eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)) ?_
    intro z hz
    exact heq_gt z hz
  have h_final := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq h_lhs_an h_rhs_an hU_conn h2U h_ev hs
  dsimp only at h_final
  rw [h_final, setIntegral_Ioi_eq_mellin_indicator _ j hc_pos.le (s - 1 / 2),
    setIntegral_Ioi_eq_mellin_indicator _ j hc_pos.le (1 / 2 - s)]

/-! ### 3. Uniform Gamma Bound and Boundary / Strip Bounds on `liuK` -/

lemma norm_Complex_Gamma_le_inv_re_add_one {w : ℂ} (hw0 : 0 < w.re) (hw2 : w.re ≤ 2) :
    ‖Complex.Gamma w‖ ≤ 1 / w.re + 1 := by
  rw [Complex.Gamma_eq_integral hw0, Complex.GammaIntegral]
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (w.re - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hw0
  have h_norm_le : ‖∫ x in Set.Ioi (0 : ℝ), ↑(-x).exp * (x : ℂ) ^ (w - 1)‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (w.re - 1) := by
    calc
      ‖∫ x in Set.Ioi (0 : ℝ), ↑(-x).exp * (x : ℂ) ^ (w - 1)‖
          ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(↑(-x).exp : ℂ) * (x : ℂ) ^ (w - 1)‖ :=
            norm_integral_le_integral_norm _
      _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (w.re - 1) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  conv_rhs at h_norm_le =>
    rw [← Set.Ioc_union_Ioi_eq_Ioi (@zero_le_one ℝ _ _ _ _),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have h1 : (∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (w.re - 1)) ≤ 1 / w.re := by
    have hpow_int : IntegrableOn (fun x : ℝ => x ^ (w.re - 1)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hmono : (∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (w.re - 1)) ≤
        ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (w.re - 1) := by
      refine setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self) hpow_int measurableSet_Ioc fun x hx => ?_
      have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      exact mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) hexp1
    have heval : (∫ x in Set.Ioc (0 : ℝ) 1, x ^ (w.re - 1)) = 1 / w.re := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        _root_.integral_rpow (Or.inl (by linarith : (-1 : ℝ) < w.re - 1))]
      simp only [sub_add_cancel, Real.one_rpow, Real.zero_rpow hw0.ne', sub_zero]
    linarith
  have h2 : (∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ (w.re - 1)) ≤ 1 := by
    have hint2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 : ℝ) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent two_pos
    have hmono : (∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ (w.re - 1)) ≤
        ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) := by
      refine setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))
        (hint2.mono_set (Set.Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun x hx => ?_
      rw [Set.mem_Ioi] at hx
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
        (Real.exp_pos _).le
    have hsub : (∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1)) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) := by
      refine setIntegral_mono_set hint2
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx =>
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)))
        (ae_of_all _ (Set.Ioi_subset_Ioi zero_le_one))
    have hgam2 : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1)) = 1 := by
      calc
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1))
            = Real.Gamma 2 := (Real.Gamma_eq_integral two_pos).symm
        _ = Real.Gamma ((1 : ℕ) + 1 : ℝ) := by norm_num
        _ = (Nat.factorial 1 : ℝ) := Real.Gamma_nat_eq_factorial 1
        _ = 1 := by norm_num
    linarith
  linarith

lemma norm_liuGamma_le_three {j : ℕ} (hj : j ≤ 1) {z : ℂ} (hz1 : 1 / 2 ≤ z.re) (hz2 : z.re ≤ 2) :
    ‖liuGamma j z‖ ≤ 3 := by
  unfold liuGamma Complex.Gammaℝ
  set w : ℂ := (z + (j : ℂ)) / 2
  have hw_re1 : (1 / 4 : ℝ) ≤ w.re := by
    dsimp [w]
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]
    linarith [show (0 : ℝ) ≤ j by positivity]
  have hw_re2 : w.re ≤ 3 / 2 := by
    dsimp [w]
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]
    have hjr : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    linarith
  have hpi_le : ‖(Real.pi : ℂ) ^ (-(z + (j : ℂ)) / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hexp_re : (-(z + (j : ℂ)) / 2).re ≤ 0 := by
      rw [Complex.div_ofNat_re, Complex.neg_re, Complex.add_re, Complex.natCast_re]
      linarith [show (0 : ℝ) ≤ j by positivity]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) hexp_re
  have hgam_le : ‖Complex.Gamma w‖ ≤ 5 := by
    have h := norm_Complex_Gamma_le_inv_re_add_one (by linarith) (by linarith)
    have hinv : 1 / w.re ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  rw [norm_div, Complex.norm_ofNat, norm_mul]
  have hmul : ‖(Real.pi : ℂ) ^ (-(z + (j : ℂ)) / 2)‖ * ‖Complex.Gamma w‖ ≤ 1 * 5 := by gcongr
  linarith

lemma norm_liuGamma_le_one_of_re_two {j : ℕ} (hj : j ≤ 1) {z : ℂ} (hz : z.re = 2) :
    ‖liuGamma j z‖ ≤ 1 := by
  unfold liuGamma Complex.Gammaℝ
  set w : ℂ := (z + (j : ℂ)) / 2
  have hw_re1 : 1 ≤ w.re := by
    dsimp [w]
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re, hz]
    linarith [show (0 : ℝ) ≤ j by positivity]
  have hw_re2 : w.re ≤ 3 / 2 := by
    dsimp [w]
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re, hz]
    have hjr : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    linarith
  have hpi_le : ‖(Real.pi : ℂ) ^ (-(z + (j : ℂ)) / 2)‖ ≤ 1 / 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hexp_re : (-(z + (j : ℂ)) / 2).re ≤ -1 := by
      rw [Complex.div_ofNat_re, Complex.neg_re, Complex.add_re, Complex.natCast_re, hz]
      linarith [show (0 : ℝ) ≤ j by positivity]
    calc
      Real.pi ^ (-(z + (j : ℂ)) / 2).re ≤ Real.pi ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) hexp_re
      _ = Real.pi⁻¹ := Real.rpow_neg_one Real.pi
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two Real.two_le_pi
      _ = 1 / 2 := by norm_num
  have hgam_le : ‖Complex.Gamma w‖ ≤ 2 := by
    have h := norm_Complex_Gamma_le_inv_re_add_one (by linarith) (by linarith)
    have hinv : 1 / w.re ≤ 1 := (div_le_one (by linarith)).mpr hw_re1
    linarith
  rw [norm_div, Complex.norm_ofNat, norm_mul]
  have hmul : ‖(Real.pi : ℂ) ^ (-(z + (j : ℂ)) / 2)‖ * ‖Complex.Gamma w‖ ≤ (1 / 2) * 2 := by gcongr
  linarith

lemma liuJ_nonneg_of_pos (Q : ℕ) (ψ : DirichletCharacter ℂ Q) {T_an : ℝ} (hT : 0 < T_an) :
    0 ≤ liuJ Q ψ T_an := by
  unfold liuJ
  refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
  rw [Set.mem_Ioi] at hy
  exact mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (inv_nonneg.mpr (le_trans (inv_nonneg.mpr hT.le) hy.le))

private lemma abs_moebius_mul_char_le_one {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (n : ℕ) :
    ‖(ArithmeticFunction.moebius n : ℂ) * ψ n‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_intCast]
  have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  calc
    |(ArithmeticFunction.moebius n : ℝ)| * ‖ψ n‖ ≤ 1 * 1 :=
      mul_le_mul hm (ψ.norm_le_one n) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma integrableOn_liuJ_integrand {Q : ℕ} (ψ : DirichletCharacter ℂ Q)
    {T_an : ℝ} (hT : 0 < T_an) :
    IntegrableOn (fun y => (‖liuTheta (fun n => ψ n) (if ψ.Even then 0 else 1) y‖ +
      ‖liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) (if ψ.Even then 0 else 1) y‖) * y⁻¹)
      (Set.Ioi (T_an⁻¹)) := by
  set j := if ψ.Even then 0 else 1
  have hj : j ≤ 1 := by dsimp [j]; split_ifs <;> norm_num
  have hT_inv : 0 < T_an⁻¹ := inv_pos.mpr hT
  have h_sub : Set.Ioi (T_an⁻¹) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hT_inv.le
  have h1 : IntegrableOn (fun y => ‖liuTheta (fun n => ψ n) j y‖ * y⁻¹) (Set.Ioi (T_an⁻¹)) := by
    have hm : IntegrableOn (fun y : ℝ => ‖(y : ℂ) ^ ((0 : ℂ) - 1) • (Set.Ioi (T_an⁻¹)).indicator
        (liuTheta (fun n => ψ n) j) y‖) (Set.Ioi 0) :=
      (mellinConvergent_indicator_liuTheta (fun n => ψ.norm_le_one n) hj hT_inv (0 : ℂ)).norm
    have hm' := hm.mono_set h_sub
    refine hm'.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := h_sub hy
    dsimp only
    rw [smul_eq_mul, Set.indicator_of_mem (Set.mem_Ioi.mpr hy), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0, zero_sub, Complex.neg_re, Complex.one_re,
      Real.rpow_neg_one, mul_comm]
  have h2 : IntegrableOn (fun y => ‖liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) j y‖ * y⁻¹)
      (Set.Ioi (T_an⁻¹)) := by
    have hm : IntegrableOn (fun y : ℝ => ‖(y : ℂ) ^ ((0 : ℂ) - 1) • (Set.Ioi (T_an⁻¹)).indicator
        (liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) j) y‖) (Set.Ioi 0) :=
      (mellinConvergent_indicator_liuTheta (abs_moebius_mul_char_le_one ψ) hj hT_inv (0 : ℂ)).norm
    have hm' := hm.mono_set h_sub
    refine hm'.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := h_sub hy
    dsimp only
    rw [smul_eq_mul, Set.indicator_of_mem (Set.mem_Ioi.mpr hy), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0, zero_sub, Complex.neg_re, Complex.one_re,
      Real.rpow_neg_one, mul_comm]
  refine (h1.add h2).congr_fun (fun y _ => ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  ring

private lemma integrableOn_liuTheta_cut {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    {c : ℝ} (hc : 0 < c) (w : ℂ) :
    IntegrableOn (fun y => liuTheta a j y * (y : ℂ) ^ w * (y⁻¹ : ℂ)) (Set.Ioi c) := by
  have hm := mellinConvergent_indicator_liuTheta ha hj hc w
  have hm' := hm.mono_set (Set.Ioi_subset_Ioi hc.le)
  refine hm'.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy0 : 0 < y := lt_trans hc hy
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  calc
    (y : ℂ) ^ (w - 1) • (Set.Ioi c).indicator (liuTheta a j) y
        = (y : ℂ) ^ (w - 1) * liuTheta a j y := by
            rw [smul_eq_mul, Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
    _ = (y : ℂ) ^ w * (y : ℂ) ^ (-1 : ℂ) * liuTheta a j y := by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ hyc]
    _ = liuTheta a j y * (y : ℂ) ^ w * (y⁻¹ : ℂ) := by
          rw [Complex.cpow_neg_one]; ring

private lemma norm_mellin_cut_le_J {Q : ℕ} (ψ : DirichletCharacter ℂ Q) {T_an c : ℝ}
    (hT : 0 < T_an) (hc : 0 < c) (hsub_c : T_an⁻¹ ≤ c)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (ha_le : ∀ y > 0, ‖liuTheta a (if ψ.Even then 0 else 1) y‖ ≤
      ‖liuTheta (fun n => ψ n) (if ψ.Even then 0 else 1) y‖ +
        ‖liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) (if ψ.Even then 0 else 1) y‖)
    {w : ℂ} (hw : w.re = 0) :
    ‖∫ y in Set.Ioi c, liuTheta a (if ψ.Even then 0 else 1) y * (y : ℂ) ^ w * (y⁻¹ : ℂ)‖ ≤
      liuJ Q ψ T_an := by
  set j := if ψ.Even then 0 else 1
  have hj : j ≤ 1 := by dsimp [j]; split_ifs <;> norm_num
  have hJ_int := integrableOn_liuJ_integrand ψ hT
  have h_sub : Set.Ioi c ⊆ Set.Ioi (T_an⁻¹) := Set.Ioi_subset_Ioi hsub_c
  calc
    ‖∫ y in Set.Ioi c, liuTheta a j y * (y : ℂ) ^ w * (y⁻¹ : ℂ)‖
        ≤ ∫ y in Set.Ioi c, ‖liuTheta a j y * (y : ℂ) ^ w * (y⁻¹ : ℂ)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ioi c,
          (‖liuTheta (fun n => ψ n) j y‖ +
            ‖liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) j y‖) * y⁻¹ := by
        refine setIntegral_mono_on (integrableOn_liuTheta_cut ha hj hc w).norm
          (hJ_int.mono_set h_sub) measurableSet_Ioi fun y hy => ?_
        have hy0 : 0 < y := lt_trans hc hy
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, hw, Real.rpow_zero,
          mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy0.le]
        exact mul_le_mul_of_nonneg_right (ha_le y hy0) (inv_nonneg.mpr hy0.le)
    _ ≤ liuJ Q ψ T_an := by
        refine setIntegral_mono_set hJ_int ?_ (ae_of_all _ h_sub)
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
        rw [Set.mem_Ioi] at hy
        exact mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (inv_nonneg.mpr (le_trans (inv_nonneg.mpr hT.le) hy.le))

lemma norm_liuK_le_half_line {Q : ℕ} [NeZero Q] (hQ : 1 < Q)
    {ψ : DirichletCharacter ℂ Q} (hψ : ψ.IsPrimitive)
    {T_an : ℝ} (hTQ : T_an⁻¹ ≤ (Q : ℝ) ^ (-1 / 2 : ℝ)) (hT_pos : 0 < T_an)
    {z : ℂ} (hz : z.re = 1 / 2) :
    ‖liuK Q ψ T_an z‖ ≤ 2 * (liuJ Q ψ T_an + 3) ^ 2 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hc_pos : 0 < (Q : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  have hT_inv : 0 < T_an⁻¹ := inv_pos.mpr hT_pos
  set j := if ψ.Even then 0 else 1
  have hj : j ≤ 1 := by dsimp [j]; split_ifs <;> norm_num
  have h_re_zero : (z - 1 / 2).re = 0 ∧ (1 / 2 - z).re = 0 := by
    rw [Complex.sub_re, Complex.sub_re, hz]; norm_num
  have h_int1 := norm_mellin_cut_le_J ψ hT_pos hc_pos hTQ (fun n => ψ n) (fun n => ψ.norm_le_one n)
    (fun y _ => le_add_of_nonneg_right (norm_nonneg _)) h_re_zero.1
  have h_int2 := norm_mellin_cut_le_J ψ hT_pos hc_pos hTQ (fun n => ψ⁻¹ n) (fun n => ψ⁻¹.norm_le_one n)
    (fun y _ => by rw [norm_liuTheta_eq_inv ψ j y]; exact le_add_of_nonneg_right (norm_nonneg _))
    h_re_zero.2
  have hM_le : ‖liuM Q ψ T_an z‖ ≤ liuJ Q ψ T_an := by
    unfold liuM
    exact norm_mellin_cut_le_J ψ hT_pos hT_inv le_rfl
      (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) (abs_moebius_mul_char_le_one ψ)
      (fun y _ => le_add_of_nonneg_left (norm_nonneg _)) h_re_zero.1
  have hGL_le : ‖liuGamma j z * DirichletCharacter.LFunction ψ z‖ ≤ 2 * liuJ Q ψ T_an := by
    have hsplit := liuGamma_mul_LFunction_eq_split hQ hψ (by linarith : 0 < z.re)
    dsimp only at hsplit
    rw [hsplit]
    have hroot : ‖DirichletCharacter.rootNumber ψ‖ = 1 := norm_rootNumber_of_isPrimitive hψ
    have hQpow : ‖(Q : ℂ) ^ (1 / 2 - z)‖ = 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hQ_pos, h_re_zero.2, Real.rpow_zero]
    calc
      ‖(∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
          liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)) +
          DirichletCharacter.rootNumber ψ * (Q : ℂ) ^ (1 / 2 - z) *
            (∫ u in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
              liuTheta (fun n => ψ⁻¹ n) j u * (u : ℂ) ^ (1 / 2 - z) * (u⁻¹ : ℂ))‖
          ≤ ‖∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
              liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖ +
            ‖DirichletCharacter.rootNumber ψ * (Q : ℂ) ^ (1 / 2 - z) *
              (∫ u in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
                liuTheta (fun n => ψ⁻¹ n) j u * (u : ℂ) ^ (1 / 2 - z) * (u⁻¹ : ℂ))‖ :=
            norm_add_le _ _
      _ = ‖∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
              liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖ +
            ‖DirichletCharacter.rootNumber ψ‖ * ‖(Q : ℂ) ^ (1 / 2 - z)‖ *
              ‖∫ u in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
                liuTheta (fun n => ψ⁻¹ n) j u * (u : ℂ) ^ (1 / 2 - z) * (u⁻¹ : ℂ)‖ := by
            rw [norm_mul, norm_mul]
      _ = ‖∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
              liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖ +
            ‖∫ u in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
              liuTheta (fun n => ψ⁻¹ n) j u * (u : ℂ) ^ (1 / 2 - z) * (u⁻¹ : ℂ)‖ := by
            rw [hroot, hQpow, one_mul, one_mul]
      _ ≤ liuJ Q ψ T_an + liuJ Q ψ T_an := add_le_add h_int1 h_int2
      _ = 2 * liuJ Q ψ T_an := by ring
  have hG2_le : ‖liuGamma j z ^ 2‖ ≤ 9 := by
    rw [norm_pow]
    have hG := norm_liuGamma_le_three hj (by linarith : 1 / 2 ≤ z.re) (by linarith : z.re ≤ 2)
    nlinarith [norm_nonneg (liuGamma j z)]
  have hJ0 : 0 ≤ liuJ Q ψ T_an := liuJ_nonneg_of_pos Q ψ hT_pos
  unfold liuK
  dsimp only
  calc
    ‖liuGamma j z * DirichletCharacter.LFunction ψ z * liuM Q ψ T_an z - liuGamma j z ^ 2‖
        ≤ ‖liuGamma j z * DirichletCharacter.LFunction ψ z * liuM Q ψ T_an z‖ +
            ‖liuGamma j z ^ 2‖ := norm_sub_le _ _
    _ = ‖liuGamma j z * DirichletCharacter.LFunction ψ z‖ * ‖liuM Q ψ T_an z‖ +
          ‖liuGamma j z ^ 2‖ := by rw [norm_mul]
    _ ≤ (2 * liuJ Q ψ T_an) * liuJ Q ψ T_an + 9 := by gcongr
    _ ≤ 2 * (liuJ Q ψ T_an + 3) ^ 2 := by nlinarith

private lemma norm_LSeries_le_two {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {z : ℂ} (hz : z.re = 2) :
    ‖LSeries a z‖ ≤ 2 := by
  have hsum : Summable fun n : ℕ => LSeries.term a z n := LSeriesSummable_of_bounded ha (by linarith)
  have hnorm_sum : Summable fun n : ℕ => ‖LSeries.term a z n‖ := hsum.norm
  have htel : HasSum (fun k : ℕ => (1 / ((k + 1 : ℕ) : ℝ)) - 1 / ((k + 2 : ℕ) : ℝ)) 1 := by
    have hlim : Tendsto (fun n : ℕ => 1 - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h_inv := tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa [one_div, Function.comp_def] using h_inv
    rw [sub_zero] at hlim
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) h2))]
    refine hlim.congr fun n => ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have heq : n + 1 + 1 = n + 2 := by omega
      rw [heq]
      ring
  have htail : ∑' k : ℕ, ‖LSeries.term a z (k + 2)‖ ≤ 1 := by
    have hbd : ∀ k : ℕ, ‖LSeries.term a z (k + 2)‖ ≤
        (1 / ((k + 1 : ℕ) : ℝ)) - 1 / ((k + 2 : ℕ) : ℝ) := by
      intro k
      have hk0 : k + 2 ≠ 0 := by omega
      have hpos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      simp only [LSeries.term, hk0, ↓reduceIte, norm_div]
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, hz]
      have h1 : ‖a (k + 2)‖ / ((k + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact div_le_div_of_nonneg_right (ha (k + 2)) (by positivity)
      have h2 : 1 / ((k + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤
          (1 / ((k + 1 : ℕ) : ℝ)) - 1 / ((k + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity]
      exact h1.trans h2
    have htail_sum : Summable fun k : ℕ => ‖LSeries.term a z (k + 2)‖ :=
      (summable_nat_add_iff 2).mpr hnorm_sum
    exact (Summable.tsum_le_tsum hbd htail_sum htel.summable).trans htel.tsum_eq.le
  calc
    ‖LSeries a z‖ = ‖∑' n : ℕ, LSeries.term a z n‖ := rfl
    _ ≤ ∑' n : ℕ, ‖LSeries.term a z n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ‖LSeries.term a z 0‖ + ‖LSeries.term a z 1‖ + ∑' k : ℕ, ‖LSeries.term a z (k + 2)‖ := by
          rw [hnorm_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hnorm_sum).tsum_eq_zero_add]
          simp only [← add_assoc]
    _ ≤ 0 + 1 + 1 := by
          gcongr
          · simp [LSeries.term]
          · simp [LSeries.term, ha 1]
    _ = 2 := by norm_num

lemma norm_liuK_le_two_line {Q : ℕ} [NeZero Q]
    (ψ : DirichletCharacter ℂ Q) {T_an : ℝ} (hT1 : 1 ≤ T_an) {z : ℂ} (hz : z.re = 2) :
    ‖liuK Q ψ T_an z‖ ≤ 4 * T_an⁻¹ := by
  have hT_pos : 0 < T_an := by linarith
  have hT_inv_pos : 0 < T_an⁻¹ := inv_pos.mpr hT_pos
  have hT_inv_le1 : T_an⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  set j := if ψ.Even then 0 else 1
  have hj : j ≤ 1 := by dsimp [j]; split_ifs <;> norm_num
  set a : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n
  have ha_bd : ∀ n, ‖a n‖ ≤ 1 := abs_moebius_mul_char_le_one ψ
  obtain ⟨hconv, hmel⟩ := mellin_liuTheta_eq_LSeries ha_bd hj (by linarith : 1 < z.re)
  have hconv_i : IntegrableOn (fun y => liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)) (Set.Ioi 0) :=
    hconv.congr_fun (fun y hy => (liuTheta_integrand_eq_mellin a j z hy).symm) measurableSet_Ioi
  have hsplit : (∫ y in Set.Ioc 0 (T_an⁻¹), liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)) +
      liuM Q ψ T_an z = liuGamma j z * LSeries a z := by
    unfold liuM
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hconv_i.mono_set Set.Ioc_subset_Ioi_self) (hconv_i.mono_set (Set.Ioi_subset_Ioi hT_inv_pos.le)),
      Set.Ioc_union_Ioi_eq_Ioi hT_inv_pos.le]
    exact hmel
  have hL_eq : LSeries (fun n => ψ n) z * LSeries a z = 1 := by
    have ha_eq : (fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) = a := by
      funext n; simp [a, mul_comm]
    have hm := DirichletCharacter.LSeries.mul_mu_eq_one ψ (by linarith : 1 < z.re)
    simpa only [ha_eq] using hm
  have hLF : DirichletCharacter.LFunction ψ z = LSeries (fun n => ψ n) z :=
    DirichletCharacter.LFunction_eq_LSeries ψ (by linarith : 1 < z.re)
  have hK_eq : liuK Q ψ T_an z =
      -(liuGamma j z * DirichletCharacter.LFunction ψ z *
        ∫ y in Set.Ioc 0 (T_an⁻¹), liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)) := by
    unfold liuK
    have hM_eq : liuM Q ψ T_an z = liuGamma j z * LSeries a z -
        ∫ y in Set.Ioc 0 (T_an⁻¹), liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ) :=
      eq_sub_of_add_eq' hsplit
    change liuGamma j z * DirichletCharacter.LFunction ψ z * liuM Q ψ T_an z - liuGamma j z ^ 2 = _
    rw [hM_eq, hLF]
    calc
      liuGamma j z * LSeries (fun n => ψ n) z * (liuGamma j z * LSeries a z -
          ∫ y in Set.Ioc 0 (T_an⁻¹), liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)) - liuGamma j z ^ 2
          = liuGamma j z ^ 2 * (LSeries (fun n => ψ n) z * LSeries a z) - liuGamma j z ^ 2 -
              liuGamma j z * LSeries (fun n => ψ n) z *
                ∫ y in Set.Ioc 0 (T_an⁻¹), liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ) := by ring
      _ = -(liuGamma j z * LSeries (fun n => ψ n) z *
            ∫ y in Set.Ioc 0 (T_an⁻¹), liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)) := by
          rw [hL_eq, mul_one, sub_self, zero_sub]
  have h_int_bd : ‖∫ y in Set.Ioc 0 (T_an⁻¹), liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖ ≤
      2 * T_an⁻¹ := by
    have hconst : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Ioc 0 (T_an⁻¹)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    calc
      ‖∫ y in Set.Ioc 0 (T_an⁻¹), liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖
          ≤ ∫ y in Set.Ioc 0 (T_an⁻¹), ‖liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc 0 (T_an⁻¹), (2 : ℝ) := by
            refine setIntegral_mono_on (hconv_i.mono_set Set.Ioc_subset_Ioi_self).norm hconst
              measurableSet_Ioc fun y hy => ?_
            have hy0 : 0 < y := hy.1
            have hy1 : y ≤ 1 := hy.2.trans hT_inv_le1
            have hsm := liuTheta_small_y_bound ha_bd hj hy0 hy1
            have hzre : (z - 1 / 2).re = 3 / 2 := by rw [Complex.sub_re, hz]; norm_num
            rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, hzre,
              norm_inv, Complex.norm_real, Real.norm_of_nonneg hy0.le]
            have hpow : y ^ (-1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) * y⁻¹ = 1 := by
              calc
                y ^ (-1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) * y⁻¹
                    = y ^ (-1 / 2 + 3 / 2 : ℝ) * y ^ (-1 : ℝ) := by
                        rw [← Real.rpow_add hy0, Real.rpow_neg_one]
                _ = y ^ (1 : ℝ) * y ^ (-1 : ℝ) := by norm_num
                _ = y ^ (1 + (-1) : ℝ) := (Real.rpow_add hy0 _ _).symm
                _ = 1 := by norm_num
            calc
              ‖liuTheta a j y‖ * y ^ (3 / 2 : ℝ) * y⁻¹
                  ≤ (2 * y ^ (-1 / 2 : ℝ)) * y ^ (3 / 2 : ℝ) * y⁻¹ := by gcongr
              _ = 2 * (y ^ (-1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) * y⁻¹) := by ring
              _ = 2 := by rw [hpow, mul_one]
      _ = 2 * T_an⁻¹ := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT_inv_pos.le, sub_zero]
            ring
  have hG1 := norm_liuGamma_le_one_of_re_two hj hz
  have hL2 : ‖DirichletCharacter.LFunction ψ z‖ ≤ 2 := by rw [hLF]; exact norm_LSeries_le_two (fun n => ψ.norm_le_one n) hz
  rw [hK_eq, norm_neg, norm_mul, norm_mul]
  calc
    ‖liuGamma j z‖ * ‖DirichletCharacter.LFunction ψ z‖ *
        ‖∫ y in Set.Ioc 0 (T_an⁻¹), liuTheta a j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖
        ≤ 1 * 2 * (2 * T_an⁻¹) := by gcongr
    _ = 4 * T_an⁻¹ := by ring

lemma norm_liuK_bounded_strip {Q : ℕ} [NeZero Q] (hQ : 1 < Q)
    {ψ : DirichletCharacter ℂ Q} (hψ : ψ.IsPrimitive) {T_an : ℝ} (hT : 1 ≤ T_an) :
    ∃ B : ℝ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → ‖liuK Q ψ T_an z‖ ≤ B := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hT_pos : 0 < T_an := by linarith
  have hT_inv : 0 < T_an⁻¹ := inv_pos.mpr hT_pos
  have hc_pos : 0 < (Q : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  set j := if ψ.Even then 0 else 1
  have hj : j ≤ 1 := by dsimp [j]; split_ifs <;> norm_num
  -- Note for any y ≥ c > 0 and 1/2 ≤ z.re ≤ 2:
  -- ‖y^(z - 1/2)‖ = y^(z.re - 1/2) ≤ 1 + y^(3/2), and ‖y^(1/2 - z)‖ = y^(1/2 - z.re) ≤ max (c^(-3/2)) 1.
  let H_env : ℝ → ℝ := fun a =>
    ∫ y in Set.Ioi a, ‖liuTheta (fun n => ψ n) j y‖ * (1 + y ^ (3 / 2 : ℝ)) * y⁻¹ +
      ‖liuTheta (fun n => ψ⁻¹ n) j y‖ * (1 + a ^ (-3 / 2 : ℝ)) * y⁻¹
  have h_env_int : ∀ a : ℝ, 0 < a → ∀ w : ℂ, -3 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      ‖∫ y in Set.Ioi a, liuTheta f j y * (y : ℂ) ^ w * (y⁻¹ : ℂ)‖ ≤
        ∫ y in Set.Ioi a, (1 + a ^ (-3 / 2 : ℝ)) * ‖liuTheta f j y‖ * (1 + y ^ (3 / 2 : ℝ)) * y⁻¹ := by
    intro a ha w hw1 hw2 f hf
    have h_int_w := integrableOn_liuTheta_cut hf hj ha w
    have h_int_0 : IntegrableOn (fun y => ‖liuTheta f j y * (y : ℂ) ^ (0 : ℂ) * (y⁻¹ : ℂ)‖) (Set.Ioi a) :=
      (integrableOn_liuTheta_cut hf hj ha (0 : ℂ)).norm
    have h_int_32 : IntegrableOn (fun y => ‖liuTheta f j y * (y : ℂ) ^ (3 / 2 : ℂ) * (y⁻¹ : ℂ)‖) (Set.Ioi a) :=
      (integrableOn_liuTheta_cut hf hj ha (3 / 2 : ℂ)).norm
    have h_major : IntegrableOn (fun y : ℝ =>
        (1 + a ^ (-3 / 2 : ℝ)) * ‖liuTheta f j y‖ * (1 + y ^ (3 / 2 : ℝ)) * y⁻¹) (Set.Ioi a) := by
      -- Since `y > a`, `(1 + y^(3/2))` is covered by `‖liuTheta‖ * y⁻¹ + ‖liuTheta * y^(3/2)‖ * y⁻¹`
      have hA : IntegrableOn (fun y => ‖liuTheta f j y‖ * y⁻¹) (Set.Ioi a) := by
        refine h_int_0.congr_fun (fun y hy => ?_) measurableSet_Ioi
        have hy0 : 0 < y := lt_trans ha hy
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.zero_re,
          Real.rpow_zero, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy0.le]
      have hB : IntegrableOn (fun y => ‖liuTheta f j y‖ * y ^ (3 / 2 : ℝ) * y⁻¹) (Set.Ioi a) := by
        refine h_int_32.congr_fun (fun y hy => ?_) measurableSet_Ioi
        have hy0 : 0 < y := lt_trans ha hy
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
          show (3 / 2 : ℂ).re = 3 / 2 by norm_num, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hy0.le]
      have hsum : IntegrableOn (fun y => (1 + a ^ (-3 / 2 : ℝ)) *
          (‖liuTheta f j y‖ * y⁻¹ + ‖liuTheta f j y‖ * y ^ (3 / 2 : ℝ) * y⁻¹)) (Set.Ioi a) :=
        (hA.add hB).const_mul (1 + a ^ (-3 / 2 : ℝ))
      refine hsum.congr_fun (fun y _ => ?_) measurableSet_Ioi
      ring
    calc
      ‖∫ y in Set.Ioi a, liuTheta f j y * (y : ℂ) ^ w * (y⁻¹ : ℂ)‖
          ≤ ∫ y in Set.Ioi a, ‖liuTheta f j y * (y : ℂ) ^ w * (y⁻¹ : ℂ)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y in Set.Ioi a,
            (1 + a ^ (-3 / 2 : ℝ)) * ‖liuTheta f j y‖ * (1 + y ^ (3 / 2 : ℝ)) * y⁻¹ := by
          refine setIntegral_mono_on h_int_w.norm h_major measurableSet_Ioi fun y hy => ?_
          have hy0 : 0 < y := lt_trans ha hy
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
            norm_inv, Complex.norm_real, Real.norm_of_nonneg hy0.le]
          have hy_w : y ^ w.re ≤ (1 + a ^ (-3 / 2 : ℝ)) * (1 + y ^ (3 / 2 : ℝ)) := by
            by_cases hy1 : 1 ≤ y
            · have h1 : y ^ w.re ≤ y ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 hw2
              have ha_nn : 0 ≤ a ^ (-3 / 2 : ℝ) := Real.rpow_nonneg ha.le _
              have hy_nn : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
              nlinarith
            · push Not at hy1
              have h1 : y ^ w.re ≤ y ^ (-3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hy0 hy1.le hw1
              have h2 : y ^ (-3 / 2 : ℝ) ≤ a ^ (-3 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos ha (le_of_lt hy) (by norm_num)
              have h3 : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
              have ha_nn : 0 ≤ a ^ (-3 / 2 : ℝ) := Real.rpow_nonneg ha.le _
              nlinarith
          calc
            ‖liuTheta f j y‖ * y ^ w.re * y⁻¹
                ≤ ‖liuTheta f j y‖ * ((1 + a ^ (-3 / 2 : ℝ)) * (1 + y ^ (3 / 2 : ℝ))) * y⁻¹ := by
                  gcongr
            _ = (1 + a ^ (-3 / 2 : ℝ)) * ‖liuTheta f j y‖ * (1 + y ^ (3 / 2 : ℝ)) * y⁻¹ := by ring
  set B1 := ∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
    (1 + ((Q : ℝ) ^ (-1 / 2 : ℝ)) ^ (-3 / 2 : ℝ)) * ‖liuTheta (fun n => ψ n) j y‖ *
      (1 + y ^ (3 / 2 : ℝ)) * y⁻¹
  set B2 := ∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
    (1 + ((Q : ℝ) ^ (-1 / 2 : ℝ)) ^ (-3 / 2 : ℝ)) * ‖liuTheta (fun n => ψ⁻¹ n) j y‖ *
      (1 + y ^ (3 / 2 : ℝ)) * y⁻¹
  set BM := ∫ y in Set.Ioi (T_an⁻¹),
    (1 + (T_an⁻¹) ^ (-3 / 2 : ℝ)) *
      ‖liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) j y‖ *
      (1 + y ^ (3 / 2 : ℝ)) * y⁻¹
  set Qmax : ℝ := 1 + (Q : ℝ) ^ (-3 / 2 : ℝ)
  refine ⟨(B1 + Qmax * B2) * BM + 9, fun z hz1 hz2 => ?_⟩
  have hsplit := liuGamma_mul_LFunction_eq_split hQ hψ (by linarith : 0 < z.re)
  dsimp only at hsplit
  have hroot : ‖DirichletCharacter.rootNumber ψ‖ = 1 := norm_rootNumber_of_isPrimitive hψ
  have hQpow : ‖(Q : ℂ) ^ (1 / 2 - z)‖ ≤ Qmax := by
    rw [show (Q : ℂ) = ((Q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hQ_pos]
    have hre1 : -3 / 2 ≤ (1 / 2 - z).re := by rw [Complex.sub_re]; norm_num; linarith
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ.le
    calc
      (Q : ℝ) ^ (1 / 2 - z).re ≤ (Q : ℝ) ^ (0 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hQ1
        rw [Complex.sub_re]; norm_num; linarith
      _ = 1 := Real.rpow_zero _
      _ ≤ Qmax := by dsimp [Qmax]; linarith [Real.rpow_nonneg hQ_pos.le (-3 / 2 : ℝ)]
  have h1 : ‖∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
      liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖ ≤ B1 :=
    h_env_int _ hc_pos (z - 1 / 2) (by rw [Complex.sub_re]; norm_num; linarith)
      (by rw [Complex.sub_re]; norm_num; linarith) _ (fun n => ψ.norm_le_one n)
  have h2 : ‖∫ u in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
      liuTheta (fun n => ψ⁻¹ n) j u * (u : ℂ) ^ (1 / 2 - z) * (u⁻¹ : ℂ)‖ ≤ B2 :=
    h_env_int _ hc_pos (1 / 2 - z) (by rw [Complex.sub_re]; norm_num; linarith)
      (by rw [Complex.sub_re]; norm_num; linarith) _ (fun n => ψ⁻¹.norm_le_one n)
  have hM : ‖liuM Q ψ T_an z‖ ≤ BM := by
    unfold liuM
    exact h_env_int _ hT_inv (z - 1 / 2) (by rw [Complex.sub_re]; norm_num; linarith)
      (by rw [Complex.sub_re]; norm_num; linarith) _ (abs_moebius_mul_char_le_one ψ)
  have hGL : ‖liuGamma j z * DirichletCharacter.LFunction ψ z‖ ≤ B1 + Qmax * B2 := by
    rw [hsplit]
    calc
      ‖(∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
          liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)) +
          DirichletCharacter.rootNumber ψ * (Q : ℂ) ^ (1 / 2 - z) *
            (∫ u in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
              liuTheta (fun n => ψ⁻¹ n) j u * (u : ℂ) ^ (1 / 2 - z) * (u⁻¹ : ℂ))‖
          ≤ ‖∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
              liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖ +
            ‖DirichletCharacter.rootNumber ψ * (Q : ℂ) ^ (1 / 2 - z) *
              (∫ u in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
                liuTheta (fun n => ψ⁻¹ n) j u * (u : ℂ) ^ (1 / 2 - z) * (u⁻¹ : ℂ))‖ :=
            norm_add_le _ _
      _ = ‖∫ y in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
              liuTheta (fun n => ψ n) j y * (y : ℂ) ^ (z - 1 / 2) * (y⁻¹ : ℂ)‖ +
            ‖DirichletCharacter.rootNumber ψ‖ * ‖(Q : ℂ) ^ (1 / 2 - z)‖ *
              ‖∫ u in Set.Ioi ((Q : ℝ) ^ (-1 / 2 : ℝ)),
                liuTheta (fun n => ψ⁻¹ n) j u * (u : ℂ) ^ (1 / 2 - z) * (u⁻¹ : ℂ)‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ B1 + 1 * Qmax * B2 := by
            have hB2_nn : 0 ≤ B2 := (norm_nonneg _).trans h2
            rw [hroot]
            gcongr
      _ = B1 + Qmax * B2 := by ring
  have hG2 : ‖liuGamma j z ^ 2‖ ≤ 9 := by
    rw [norm_pow]
    have hG := norm_liuGamma_le_three hj hz1 hz2
    nlinarith [norm_nonneg (liuGamma j z)]
  have hGL_nn : 0 ≤ B1 + Qmax * B2 := (norm_nonneg _).trans hGL
  have hBM_nn : 0 ≤ BM := (norm_nonneg _).trans hM
  unfold liuK
  dsimp only
  calc
    ‖liuGamma j z * DirichletCharacter.LFunction ψ z * liuM Q ψ T_an z - liuGamma j z ^ 2‖
        ≤ ‖liuGamma j z * DirichletCharacter.LFunction ψ z * liuM Q ψ T_an z‖ +
            ‖liuGamma j z ^ 2‖ := norm_sub_le _ _
    _ = ‖liuGamma j z * DirichletCharacter.LFunction ψ z‖ * ‖liuM Q ψ T_an z‖ +
          ‖liuGamma j z ^ 2‖ := by rw [norm_mul]
    _ ≤ (B1 + Qmax * B2) * BM + 9 := by gcongr

/-! ### 4. Compactness Box Lower Bound and Hadamard Three-Lines (`PhragmenLindelof.vertical_strip`) -/

lemma liuGamma_box_lower_bound {β H0 : ℝ} (hβ1 : 1 / 2 < β) (hβ2 : β ≤ 1) (hH0 : 0 < H0) :
    ∃ c_Γ > 0, ∀ j ≤ 1, ∀ s : ℂ, β ≤ s.re → s.re ≤ 1 → |s.im| ≤ H0 → c_Γ ≤ ‖liuGamma j s‖ := by
  let K : Set ℂ := (Complex.re ⁻¹' Set.Icc β 1) ∩ (Complex.im ⁻¹' Set.Icc (-H0) H0)
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
  have hK_bdd : Bornology.IsBounded K := by
    refine Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr ⟨1 + H0 + 1, fun s hs => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1.1], hs.1.2⟩
    have him : |s.im| ≤ H0 := abs_le.mpr ⟨hs.2.1, hs.2.2⟩
    calc
      ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 1 + H0 + 1 := by linarith
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨(β : ℂ), ⟨by simp [hβ2], by simp [hH0.le]⟩⟩
  have h_one : ∀ j : ℕ, ∃ c > 0, ∀ s ∈ K, c ≤ ‖liuGamma j s‖ := by
    intro j
    have hcont : ContinuousOn (fun s => ‖liuGamma j s‖) K := by
      refine ContinuousOn.norm (fun s hs => ?_)
      exact (differentiableAt_liuGamma j (by linarith [hs.1.1])).continuousAt.continuousWithinAt
    obtain ⟨s_min, hs_minK, hs_min⟩ := hK_comp.exists_isMinOn hK_ne hcont
    have hpos : 0 < ‖liuGamma j s_min‖ := by
      unfold liuGamma
      rw [norm_div, Complex.norm_ofNat]
      refine div_pos (norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos ?_)) zero_lt_two
      rw [Complex.add_re, Complex.natCast_re]
      linarith [hs_minK.1.1, show (0 : ℝ) ≤ j by positivity]
    exact ⟨‖liuGamma j s_min‖, hpos, fun s hs => hs_min hs⟩
  obtain ⟨c0, hc0, h0⟩ := h_one 0
  obtain ⟨c1, hc1, h1⟩ := h_one 1
  refine ⟨min c0 c1, lt_min hc0 hc1, fun j hj s hs1 hs2 hs3 => ?_⟩
  have hsK : s ∈ K := ⟨⟨hs1, hs2⟩, abs_le.mp hs3⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact (min_le_left _ _).trans (h0 s hsK)
  · exact (min_le_right _ _).trans (h1 s hsK)

theorem zero_in_box_implies_J_gt {β H0 : ℝ} (hβ1 : 1 / 2 < β) (hβ2 : β < 1) (hH0 : 0 < H0) :
    ∃ c_box > 0, ∀ (Q : ℕ) [NeZero Q], 1 < Q →
      ∀ (ψ : DirichletCharacter ℂ Q), ψ.IsPrimitive →
      ∀ (T_an : ℝ), 1 ≤ T_an → T_an⁻¹ ≤ (Q : ℝ) ^ (-1 / 2 : ℝ) →
      (∃ s0 : ℂ, β ≤ s0.re ∧ |s0.im| ≤ H0 ∧ DirichletCharacter.LFunction ψ s0 = 0) →
      c_box * T_an ^ ((β - 1 / 2) / 3) ≤ liuJ Q ψ T_an + 3 := by
  obtain ⟨c_Γ, hc_Γ_pos, hc_Γ⟩ := liuGamma_box_lower_bound hβ1 hβ2.le hH0
  refine ⟨c_Γ / Real.sqrt 8, div_pos hc_Γ_pos (Real.sqrt_pos.mpr (by norm_num)),
    fun Q _ hQ ψ hψ T_an hT1 hTQ ⟨s0, hs0_re, hs0_im, hs0_zero⟩ => ?_⟩
  have hT_pos : 0 < T_an := by linarith
  have hT_inv_pos : 0 < T_an⁻¹ := inv_pos.mpr hT_pos
  have hs0_le1 : s0.re ≤ 1 := by
    by_contra! hgt
    have hL_eq : DirichletCharacter.LFunction ψ s0 = LSeries (fun n => ψ n) s0 :=
      DirichletCharacter.LFunction_eq_LSeries ψ hgt
    have hnz : LSeries (fun n => ψ n) s0 ≠ 0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re ψ hgt
    exact hnz (hL_eq ▸ hs0_zero)
  have hψ_ne1 : ψ ≠ 1 := by
    intro h1
    have hc_cond := hψ
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hc_cond
    omega
  set j := if ψ.Even then 0 else 1
  have hj : j ≤ 1 := by dsimp [j]; split_ifs <;> norm_num
  have hJ_nn : 0 ≤ liuJ Q ψ T_an := liuJ_nonneg_of_pos Q ψ hT_pos
  set M_a : ℝ := 2 * (liuJ Q ψ T_an + 3) ^ 2
  set M_b : ℝ := 4 * T_an⁻¹
  have hMa_pos : 0 < M_a := by positivity
  have hMb_pos : 0 < M_b := by positivity
  let g : ℂ → ℂ := fun z =>
    liuK Q ψ T_an z * Complex.exp (-((2 - z) / (3 / 2 : ℂ)) * (Real.log M_a : ℂ) -
      ((z - 1 / 2) / (3 / 2 : ℂ)) * (Real.log M_b : ℂ))
  have h_diff_K : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ (liuK Q ψ T_an) z := by
    intro z hz
    unfold liuK
    dsimp only
    have dG := differentiableAt_liuGamma j hz
    have dL := (DirichletCharacter.differentiable_LFunction hψ_ne1) z
    have dM : DifferentiableAt ℂ (liuM Q ψ T_an) z := by
      have hm_eq : liuM Q ψ T_an = fun w =>
          mellin ((Set.Ioi (T_an⁻¹)).indicator
            (liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) j)) (w - 1 / 2) := by
        ext w
        unfold liuM
        exact setIntegral_Ioi_eq_mellin_indicator _ j hT_inv_pos.le (w - 1 / 2)
      rw [hm_eq]
      have hdiff_m := differentiable_mellin_indicator_liuTheta (abs_moebius_mul_char_le_one ψ) hj hT_inv_pos
      exact DifferentiableAt.comp (𝕜 := ℂ)
        (g := mellin ((Set.Ioi (T_an⁻¹)).indicator
          (liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) j)))
        (f := fun w : ℂ => w - 1 / 2) z
        (hdiff_m (z - 1 / 2)) ((differentiableAt_id : DifferentiableAt ℂ id z).sub_const (1 / 2 : ℂ))
    exact ((dG.mul dL).mul dM).sub (dG.pow 2)
  have h_diff_g : DifferentiableOn ℂ g (Complex.re ⁻¹' Set.Icc (1 / 2) 2) := by
    intro z hz
    refine ((h_diff_K z (by linarith [hz.1])).mul ?_).differentiableWithinAt
    fun_prop
  have h_fd : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo (1 / 2) 2) := by
    have hsub_oo : Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) 2 ⊆ Complex.re ⁻¹' Set.Icc (1 / 2) 2 :=
      Set.preimage_mono Set.Ioo_subset_Icc_self
    have hsub_cl : closure (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) 2) ⊆ Complex.re ⁻¹' Set.Icc (1 / 2) 2 :=
      (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr hsub_oo
    exact ⟨(h_diff_g.mono hsub_oo), (h_diff_g.continuousOn.mono hsub_cl)⟩
  have h_exp_norm : ∀ z : ℂ,
      ‖Complex.exp (-((2 - z) / (3 / 2 : ℂ)) * (Real.log M_a : ℂ) -
        ((z - 1 / 2) / (3 / 2 : ℂ)) * (Real.log M_b : ℂ))‖ =
        M_a ^ (-((2 - z.re) / (3 / 2))) * M_b ^ (-((z.re - 1 / 2) / (3 / 2))) := by
    intro z
    rw [Complex.norm_exp]
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have hre1 : ((2 - z) / (3 / 2 : ℂ)).re = (2 - z.re) / (3 / 2) := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
        Complex.sub_re, Complex.re_ofNat]
    have hre2 : ((z - 1 / 2) / (3 / 2 : ℂ)).re = (z.re - 1 / 2) / (3 / 2) := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
        Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    rw [hre1, hre2, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hMa_pos,
      Real.rpow_def_of_pos hMb_pos]
    congr 1 <;> congr 1 <;> ring
  obtain ⟨B_K, hB_K⟩ := norm_liuK_bounded_strip hQ hψ hT1
  have hB_g : ∃ c < Real.pi / (2 - 1 / 2), ∃ B,
      g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (1 / 2) 2)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, by positivity, 0, Asymptotics.isBigO_iff.mpr
      ⟨B_K * (max 1 M_a⁻¹ * max 1 M_b⁻¹), ?_⟩⟩
    refine Filter.mem_inf_of_right ?_
    filter_upwards [Filter.mem_principal_self _] with z hz
    simp only [zero_mul, Real.exp_zero, mul_one, norm_one]
    dsimp only [g]
    rw [norm_mul, h_exp_norm]
    have hK_le : ‖liuK Q ψ T_an z‖ ≤ B_K := hB_K z hz.1.le hz.2.le
    have h_a_le : M_a ^ (-((2 - z.re) / (3 / 2))) ≤ max 1 M_a⁻¹ := by
      have hexp : -1 ≤ -((2 - z.re) / (3 / 2)) ∧ -((2 - z.re) / (3 / 2)) ≤ 0 := by
        constructor <;> linarith [hz.1, hz.2]
      by_cases hM1 : 1 ≤ M_a
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hM1 hexp.2).trans (le_max_left _ _)
      · have hMlt : M_a < 1 := not_le.mp hM1
        have hle := Real.rpow_le_rpow_of_exponent_ge hMa_pos hMlt.le hexp.1
        rw [Real.rpow_neg_one] at hle
        exact hle.trans (le_max_right _ _)
    have h_b_le : M_b ^ (-((z.re - 1 / 2) / (3 / 2))) ≤ max 1 M_b⁻¹ := by
      have hexp : -1 ≤ -((z.re - 1 / 2) / (3 / 2)) ∧ -((z.re - 1 / 2) / (3 / 2)) ≤ 0 := by
        constructor <;> linarith [hz.1, hz.2]
      by_cases hM1 : 1 ≤ M_b
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hM1 hexp.2).trans (le_max_left _ _)
      · have hMlt : M_b < 1 := not_le.mp hM1
        have hle := Real.rpow_le_rpow_of_exponent_ge hMb_pos hMlt.le hexp.1
        rw [Real.rpow_neg_one] at hle
        exact hle.trans (le_max_right _ _)
    have h_mul_le : M_a ^ (-((2 - z.re) / (3 / 2))) * M_b ^ (-((z.re - 1 / 2) / (3 / 2))) ≤
        max 1 M_a⁻¹ * max 1 M_b⁻¹ := by
      have h_a_nn : 0 ≤ M_a ^ (-((2 - z.re) / (3 / 2))) := Real.rpow_nonneg hMa_pos.le _
      have h_b_nn : 0 ≤ M_b ^ (-((z.re - 1 / 2) / (3 / 2))) := Real.rpow_nonneg hMb_pos.le _
      exact mul_le_mul h_a_le h_b_le h_b_nn (le_trans zero_le_one (le_max_left _ _))
    exact mul_le_mul hK_le h_mul_le
      (mul_nonneg (Real.rpow_nonneg hMa_pos.le _) (Real.rpow_nonneg hMb_pos.le _))
      (le_trans (norm_nonneg _) hK_le)
  have hle_a : ∀ z : ℂ, z.re = 1 / 2 → ‖g z‖ ≤ 1 := by
    intro z hz
    dsimp only [g]
    rw [norm_mul, h_exp_norm, hz]
    norm_num [Real.rpow_neg_one, Real.rpow_zero]
    have hK := norm_liuK_le_half_line hQ hψ hTQ hT_pos hz
    calc
      ‖liuK Q ψ T_an z‖ * M_a⁻¹ ≤ M_a * M_a⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hMa_pos.ne'
  have hle_b : ∀ z : ℂ, z.re = 2 → ‖g z‖ ≤ 1 := by
    intro z hz
    dsimp only [g]
    rw [norm_mul, h_exp_norm, hz]
    norm_num [Real.rpow_neg_one, Real.rpow_zero]
    have hK := norm_liuK_le_two_line ψ hT1 hz
    calc
      ‖liuK Q ψ T_an z‖ * M_b⁻¹ ≤ M_b * M_b⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hMb_pos.ne'
  have h_strip := PhragmenLindelof.vertical_strip h_fd hB_g hle_a hle_b
    (by linarith : 1 / 2 ≤ s0.re) (by linarith : s0.re ≤ 2)
  have hs0_K : ‖liuK Q ψ T_an s0‖ = ‖liuGamma j s0‖ ^ 2 := by
    unfold liuK
    dsimp only
    rw [hs0_zero, mul_zero, zero_mul, zero_sub, norm_neg, norm_pow]
  have hcG_s0 : c_Γ ^ 2 ≤ ‖liuK Q ψ T_an s0‖ := by
    rw [hs0_K]
    have h_low := hc_Γ j hj s0 hs0_re hs0_le1 hs0_im
    nlinarith [norm_nonneg (liuGamma j s0)]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (s0.re - 1 / 2) / (3 / 2) := ⟨_, rfl⟩
  have hθ_lo : (β - 1 / 2) * (2 / 3) ≤ θ := by rw [hθ]; linarith
  have hθ_hi : θ ≤ 1 / 3 := by rw [hθ]; linarith
  have hθ_pos : 0 < θ := by linarith
  have h1θ_eq : 1 - θ = (2 - s0.re) / (3 / 2) := by rw [hθ]; ring
  have h1θ_pos : 0 ≤ 1 - θ := by linarith
  have h1θ_le1 : 1 - θ ≤ 1 := by linarith
  have h_strip' : ‖liuK Q ψ T_an s0‖ * (M_a ^ (-(1 - θ)) * M_b ^ (-θ)) ≤ 1 := by
    have h0 : ‖g s0‖ ≤ 1 := h_strip
    dsimp only [g] at h0
    rwa [norm_mul, h_exp_norm, ← h1θ_eq, ← hθ] at h0
  have h_prod_le : ‖liuK Q ψ T_an s0‖ ≤ M_a ^ (1 - θ) * M_b ^ θ := by
    have hpos_pow : 0 < M_a ^ (-(1 - θ)) * M_b ^ (-θ) := by positivity
    calc
      ‖liuK Q ψ T_an s0‖
          = (‖liuK Q ψ T_an s0‖ * (M_a ^ (-(1 - θ)) * M_b ^ (-θ))) * (M_a ^ (1 - θ) * M_b ^ θ) := by
            rw [Real.rpow_neg hMa_pos.le, Real.rpow_neg hMb_pos.le]
            field_simp [(Real.rpow_pos_of_pos hMa_pos _).ne', (Real.rpow_pos_of_pos hMb_pos _).ne']
      _ ≤ 1 * (M_a ^ (1 - θ) * M_b ^ θ) := by
            exact mul_le_mul_of_nonneg_right h_strip' (by positivity)
      _ = M_a ^ (1 - θ) * M_b ^ θ := one_mul _
  have hMa_bound : M_a ^ (1 - θ) ≤ 2 * (liuJ Q ψ T_an + 3) ^ 2 := by
    have hJ3 : 1 ≤ liuJ Q ψ T_an + 3 := by linarith
    have hM_sq : M_a = 2 * (liuJ Q ψ T_an + 3) ^ 2 := rfl
    rw [hM_sq, Real.mul_rpow zero_le_two (by positivity)]
    have h2_le : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 - θ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1θ_le1
        _ = 2 := Real.rpow_one 2
    have hJ_le : ((liuJ Q ψ T_an + 3) ^ 2) ^ (1 - θ) ≤ (liuJ Q ψ T_an + 3) ^ 2 := by
      rw [← Real.rpow_natCast (liuJ Q ψ T_an + 3) 2, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hJ3 (by nlinarith)
    gcongr
  have hMb_bound : M_b ^ θ ≤ 4 * T_an ^ (-θ) := by
    dsimp only [M_b]
    rw [Real.mul_rpow (by norm_num) hT_inv_pos.le, Real.inv_rpow hT_pos.le]
    have h4_le : (4 : ℝ) ^ θ ≤ 4 := by
      calc
        (4 : ℝ) ^ θ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := Real.rpow_one 4
    rw [← Real.rpow_neg hT_pos.le]
    gcongr
  have h_key : c_Γ ^ 2 * T_an ^ θ ≤ 8 * (liuJ Q ψ T_an + 3) ^ 2 := by
    have h_comb : c_Γ ^ 2 ≤ 8 * (liuJ Q ψ T_an + 3) ^ 2 * T_an ^ (-θ) := by
      calc
        c_Γ ^ 2 ≤ M_a ^ (1 - θ) * M_b ^ θ := hcG_s0.trans h_prod_le
        _ ≤ (2 * (liuJ Q ψ T_an + 3) ^ 2) * (4 * T_an ^ (-θ)) := by
              gcongr
        _ = 8 * (liuJ Q ψ T_an + 3) ^ 2 * T_an ^ (-θ) := by ring
    calc
      c_Γ ^ 2 * T_an ^ θ ≤ (8 * (liuJ Q ψ T_an + 3) ^ 2 * T_an ^ (-θ)) * T_an ^ θ := by gcongr
      _ = 8 * (liuJ Q ψ T_an + 3) ^ 2 := by
          rw [mul_assoc, ← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have h_sqrt : c_Γ * T_an ^ (θ / 2) ≤ Real.sqrt 8 * (liuJ Q ψ T_an + 3) := by
    have hsq := Real.sqrt_le_sqrt h_key
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc_Γ_pos.le,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)] at hsq
    have hT_sqrt : Real.sqrt (T_an ^ θ) = T_an ^ (θ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le, mul_one_div]
    rwa [hT_sqrt] at hsq
  have h_exp_mono : T_an ^ ((β - 1 / 2) / 3) ≤ T_an ^ (θ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  calc
    c_Γ / Real.sqrt 8 * T_an ^ ((β - 1 / 2) / 3)
        ≤ c_Γ / Real.sqrt 8 * T_an ^ (θ / 2) := by gcongr
    _ = (c_Γ * T_an ^ (θ / 2)) / Real.sqrt 8 := by ring
    _ ≤ (Real.sqrt 8 * (liuJ Q ψ T_an + 3)) / Real.sqrt 8 := by gcongr
    _ = liuJ Q ψ T_an + 3 := by
        rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne']

end RHAssembly.PartVI.Prop46_2


