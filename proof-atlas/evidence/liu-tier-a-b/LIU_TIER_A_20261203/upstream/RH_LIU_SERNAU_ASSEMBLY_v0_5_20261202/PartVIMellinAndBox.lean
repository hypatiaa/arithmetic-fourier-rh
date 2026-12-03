import EllipticPrimeRoles

/-!
# Part VI Mellin `(106)` & `Proposition 46.2` Box-Avoidance Closure (`arXiv:2611.38136v1`)

Closes the remaining classical/elementary Part VI Mellin (`(106)`, p. 547) and
`Proposition 46.2` Markov / dyadic-shell / good-prime-avoidance machinery from
Baiying Liu (*On a complete written proof of the Riemann Hypothesis*,
`arXiv:2611.38136v1`, 27 Nov 2026, §§46–47, pp. 546–550; following Sernau `[65]`
and Alpöge `[3]`):

1. `mellin_const_Ioi_one`: `∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s) = (s - 1)⁻¹`
   for `1 < s.re`.
2. `liu_eq_106_algebraic_identity` & `liu_eq_106_numerator_vanishes_at_one`:
   exact algebraic decomposition of Liu's `(106)` (`p. 547`) showing the
   cancellation of the double pole and the removable singularity at `s = 1`.
3. `liu_residue_pos_on_real_interval`: positivity `(m : ℝ) / (φ * s * (1 - s)) > 0`
   on `(0, 1)` for `φ > 0` and `m ≥ 1`.
4. `prop_46_2_markov_bad_count`: Markov bad-prime count bound
   `(B_X.card : ℝ) ≤ T_k⁻¹ * ∑ d ∈ B_X, J d`.
5. `prop_46_2_dyadic_reciprocal_summable`: dyadic-shell bound converting
   `#{1 ≤ d ≤ X : d ∈ B} ≤ C * X ^ (1 - δ)` (`δ > 0`) into
   `Summable (fun d : B => ((d : ℕ) : ℝ)⁻¹)`.
6. `prop_46_2_existence_of_good_prime`: chains `prop_46_2_dyadic_reciprocal_summable`
   with `PartVIClosure.prop_46_2_bad_prime_avoidance` to produce `∃ d ∈ P, d ∉ B`.
7. `SeparatedLiuHoles` & `rh_of_separated_liu_holes`: separates classical textbook
   inputs (Dirichlet AP divergence, `Prop 46.2` Markov/dyadic bad-box avoidance,
   and `Lemma 46.1` Mellin positivity nonvanishing) from Liu's Parts II–V scale
   witnesses and compiles directly through `EllipticPrimeRoles.rh_of_legendre_liu_core`
   to Mathlib's `RiemannHypothesis`.

Attribution:
- Mathematical sources: Baiying Liu (`arXiv:2611.38136v1`, §§46–47), Sernau `[65]`, Alpöge `[3]`.
- Formalization workspace prepared for `saphir`.
-/

noncomputable section

namespace RHAssembly.PartVI.MellinBox

open MeasureTheory Set Finset Classical
open RHAssembly
open RHAssembly.LiuSpine
open RHAssembly.PartVI
open RHAssembly.EllipticCompare

/-! ### 1. Mellin Constant Kernel on `(1, ∞)` & Liu `(106)` Algebraic Identity -/

/-- Constant-kernel Mellin integral on `(1, ∞)` used in Liu `Lemma 46.1` (`p. 547`):
`∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s) = (s - 1)⁻¹` for `1 < s.re`. -/
theorem mellin_const_Ioi_one {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s)) = (s - 1)⁻¹ := by
  have hq : (-s).re < -1 := by
    simp only [Complex.neg_re]
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hneg : -(s - 1) ≠ 0 := neg_ne_zero.mpr hs1
  rw [integral_Ioi_cpow_of_lt hq zero_lt_one]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  rw [show (-s + 1 : ℂ) = -(s - 1) by ring]
  field_simp [hs1, hneg]

/-- Exact algebraic rearrangement of Liu `(106)` (`p. 547`) exhibiting the
pole-subtraction cancellation and exposing the `(s - 1)` factor in the numerator. -/
theorem liu_eq_106_algebraic_identity {φ s D_s D_1 : ℂ}
    (hφ : φ ≠ 0) (hs : s ≠ 0) (hs1 : s - 1 ≠ 0) :
    (D_s + (s - 1)⁻¹) / (φ * s * (s - 1)) - 1 / (φ * (s - 1) ^ 2) - ((D_1 - 1) / φ) / (s - 1) =
      (D_s - 1 - s * (D_1 - 1)) / (φ * s * (s - 1)) := by
  field_simp [hφ, hs, hs1]
  ring

/-- Explicit vanishing at `s = 1` of the numerator in Liu `(106)` (`p. 547`),
confirming the removable singularity at `s = 1`. -/
theorem liu_eq_106_numerator_vanishes_at_one (D_1 : ℂ) :
    D_1 - 1 - (1 : ℂ) * (D_1 - 1) = 0 := by
  ring

/-- Positivity of the residue-weighted Mellin denominator `(m : ℝ) / (φ * s * (1 - s))`
on the real interval `s ∈ (0, 1)` when `0 < φ` and `1 ≤ m`. -/
theorem liu_residue_pos_on_real_interval {φ s : ℝ} {m : ℕ}
    (hφ : 0 < φ) (hs0 : 0 < s) (hs1 : s < 1) (hm : 1 ≤ m) :
    0 < (m : ℝ) / (φ * s * (1 - s)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  positivity

/-! ### 2. `Proposition 46.2`: Markov Bound, Dyadic Shell Summability, & Good Primes -/

/-- Markov bad-prime count bound (`Prop 46.2`, pp. 548–549): if `T_k > 0` and
`T_k ≤ J d` on `B_X`, then `(B_X.card : ℝ) ≤ T_k⁻¹ * ∑ d ∈ B_X, J d`. -/
theorem prop_46_2_markov_bad_count {B_X : Finset ℕ} {T_k : ℝ} {J : ℕ → ℝ}
    (hT : 0 < T_k) (hJ_nonneg : ∀ d ∈ B_X, 0 ≤ J d) (hJ_ge : ∀ d ∈ B_X, T_k ≤ J d) :
    (B_X.card : ℝ) ≤ T_k⁻¹ * ∑ d ∈ B_X, J d := by
  have _hJ_nonneg : ∀ d ∈ B_X, 0 ≤ J d := hJ_nonneg
  have hsum : (B_X.card : ℝ) * T_k ≤ ∑ d ∈ B_X, J d := by
    calc
      (B_X.card : ℝ) * T_k = ∑ _d ∈ B_X, T_k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ B_X, J d := Finset.sum_le_sum hJ_ge
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT.le)
  have hcancel : T_k⁻¹ * ((B_X.card : ℝ) * T_k) = (B_X.card : ℝ) := by
    field_simp [hT.ne']
  linarith [hmul, hcancel]

private theorem geom_partial_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * (∑ k ∈ Finset.range K, r ^ k) = 1 - r ^ K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hrK_nonneg : 0 ≤ r ^ K := pow_nonneg hr0 K
  have hle : (1 - r) * (∑ k ∈ Finset.range K, r ^ k) ≤ 1 := by
    rw [hmul]
    linarith
  have hres := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1r_pos.le)
  have hcancel : (1 - r)⁻¹ * ((1 - r) * ∑ k ∈ Finset.range K, r ^ k) =
      ∑ k ∈ Finset.range K, r ^ k := by
    field_simp [h1r_pos.ne']
  linarith [hres, hcancel]

/-- Dyadic-shell summability (`Prop 46.2`, p. 549): a set `B : Set ℕ` satisfying
`#{1 ≤ d ≤ X : d ∈ B} ≤ C * X ^ (1 - δ)` for all `X ≥ 1` with `C ≥ 0` and `δ > 0`
has convergent reciprocal sum `Summable (fun d : B => ((d : ℕ) : ℝ)⁻¹)`. -/
theorem prop_46_2_dyadic_reciprocal_summable {B : Set ℕ} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (hB : ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (· ∈ B)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)) :
    Summable (fun d : B => ((d : ℕ) : ℝ)⁻¹) := by
  let g : ℕ → ℝ := B.indicator (fun n => (n : ℝ)⁻¹)
  change Summable ((fun n : ℕ => (n : ℝ)⁻¹) ∘ Subtype.val)
  rw [summable_subtype_iff_indicator]
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    by_cases hn : n ∈ B
    · simp only [g, Set.indicator_of_mem hn]
      positivity
    · simp only [g, Set.indicator_of_notMem hn]
      exact le_rfl
  have hg_zero : g 0 = 0 := by
    by_cases h0 : (0 : ℕ) ∈ B
    · simp [g, Set.indicator_of_mem h0]
    · simp [g, Set.indicator_of_notMem h0]
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := by
    have hpow : (2 : ℝ) ^ (-δ) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa [r] using hpow
  let M : ℝ := C * (2 : ℝ) ^ (1 - δ) * (1 - r)⁻¹
  have hshell : ∀ k : ℕ,
      ∑ d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g d ≤ C * (2 : ℝ) ^ (1 - δ) * r ^ k := by
    intro k
    have h2k_pos : 0 < 2 ^ k := pow_pos (by norm_num) k
    have h2k_real_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2k_pos
    have hterm_le : ∀ d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        g d ≤ if d ∈ B then ((2 ^ k : ℕ) : ℝ)⁻¹ else 0 := by
      intro d hd
      have hlo : 2 ^ k ≤ d := (Finset.mem_Ico.mp hd).1
      have hlo_r : ((2 ^ k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlo
      by_cases hdB : d ∈ B
      · simp only [g, Set.indicator_of_mem hdB, hdB, ↓reduceIte]
        exact inv_anti₀ h2k_real_pos hlo_r
      · simp only [g, Set.indicator_of_notMem hdB, hdB, ↓reduceIte, le_rfl]
    have hsub : Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Finset.Icc 1 (2 ^ (k + 1)) := by
      intro d hd
      have hd_mem := Finset.mem_Ico.mp hd
      exact Finset.mem_Icc.mpr ⟨le_trans h2k_pos hd_mem.1, hd_mem.2.le⟩
    have hsum1 :
        ∑ d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g d ≤
          ∑ d ∈ Finset.Icc 1 (2 ^ (k + 1)), (if d ∈ B then ((2 ^ k : ℕ) : ℝ)⁻¹ else 0) := by
      calc
        ∑ d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g d
            ≤ ∑ d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
                (if d ∈ B then ((2 ^ k : ℕ) : ℝ)⁻¹ else 0) := Finset.sum_le_sum hterm_le
        _ ≤ ∑ d ∈ Finset.Icc 1 (2 ^ (k + 1)),
                (if d ∈ B then ((2 ^ k : ℕ) : ℝ)⁻¹ else 0) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
              intro d _ _
              split_ifs
              · positivity
              · exact le_rfl
    have hsum_eq :
        ∑ d ∈ Finset.Icc 1 (2 ^ (k + 1)), (if d ∈ B then ((2 ^ k : ℕ) : ℝ)⁻¹ else 0) =
          (((Finset.Icc 1 (2 ^ (k + 1))).filter (· ∈ B)).card : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hX_ge1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
    have hcard := hB (2 ^ (k + 1)) hX_ge1
    have hsum2 :
        ∑ d ∈ Finset.Icc 1 (2 ^ (k + 1)), (if d ∈ B then ((2 ^ k : ℕ) : ℝ)⁻¹ else 0) ≤
          (C * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 - δ)) * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr h2k_real_pos.le)
    have hpow_eq :
        ((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 - δ) * ((2 ^ k : ℕ) : ℝ)⁻¹ =
          (2 : ℝ) ^ (1 - δ) * r ^ k := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hpow1 : ((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 - δ) = (2 : ℝ) ^ (((k : ℝ) + 1) * (1 - δ)) := by
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul h2pos.le]
        push_cast
        ring_nf
      have hpow2 : ((2 ^ k : ℕ) : ℝ)⁻¹ = (2 : ℝ) ^ (-(k : ℝ)) := by
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg h2pos.le]
      have hrk : r ^ k = (2 : ℝ) ^ (-(k : ℝ) * δ) := by
        dsimp [r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) k, ← Real.rpow_mul h2pos.le]
        ring_nf
      rw [hpow1, hpow2, hrk, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
      congr 1
      ring
    calc
      ∑ d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g d
          ≤ C * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 - δ) * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
              linarith [hsum1, hsum2]
      _ = C * (((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 - δ) * ((2 ^ k : ℕ) : ℝ)⁻¹) := by ring
      _ = C * ((2 : ℝ) ^ (1 - δ) * r ^ k) := by rw [hpow_eq]
      _ = C * (2 : ℝ) ^ (1 - δ) * r ^ k := by ring
  have hIco_sum : ∀ K : ℕ,
      ∑ d ∈ Finset.Ico 1 (2 ^ K), g d =
        ∑ k ∈ Finset.range K, ∑ d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g d := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      rw [← Finset.sum_Ico_consecutive g h1 h2, ih, Finset.sum_range_succ]
  have hrange_le : ∀ N : ℕ, ∑ d ∈ Finset.range N, g d ≤ M := by
    intro N
    have hN_lt : N < 2 ^ N := Nat.lt_two_pow_self
    have hsub : Finset.range N ⊆ insert 0 (Finset.Ico 1 (2 ^ N)) := by
      intro d hd
      have hd_lt : d < N := Finset.mem_range.mp hd
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hd_pos, lt_trans hd_lt hN_lt⟩)
    have h1 : ∑ d ∈ Finset.range N, g d ≤ ∑ d ∈ insert 0 (Finset.Ico 1 (2 ^ N)), g d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hg_nonneg d
    have h0_notin : (0 : ℕ) ∉ Finset.Ico 1 (2 ^ N) := by simp
    have h2 : ∑ d ∈ insert 0 (Finset.Ico 1 (2 ^ N)), g d = ∑ d ∈ Finset.Ico 1 (2 ^ N), g d := by
      rw [Finset.sum_insert h0_notin, hg_zero, zero_add]
    have h3 : ∑ d ∈ Finset.Ico 1 (2 ^ N), g d ≤ ∑ k ∈ Finset.range N, C * (2 : ℝ) ^ (1 - δ) * r ^ k := by
      rw [hIco_sum N]
      exact Finset.sum_le_sum fun k _ => hshell k
    have h4 : ∑ k ∈ Finset.range N, C * (2 : ℝ) ^ (1 - δ) * r ^ k =
        (C * (2 : ℝ) ^ (1 - δ)) * ∑ k ∈ Finset.range N, r ^ k := by
      rw [← Finset.mul_sum]
    have hcoef_nonneg : 0 ≤ C * (2 : ℝ) ^ (1 - δ) :=
      mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
    have h5 : (C * (2 : ℝ) ^ (1 - δ)) * ∑ k ∈ Finset.range N, r ^ k ≤ M := by
      dsimp [M]
      exact mul_le_mul_of_nonneg_left (geom_partial_sum_le hr0 hr1 N) hcoef_nonneg
    linarith [h1, h2, h3, h4, h5]
  exact summable_of_sum_range_le hg_nonneg hrange_le

/-- Existence of a good prime (`Prop 46.2`, p. 549): chains
`prop_46_2_dyadic_reciprocal_summable` with `PartVIClosure.prop_46_2_bad_prime_avoidance`
to show that any prime class `P` with divergent reciprocal sum avoids any bad set `B`
with power-saving counting bound `#{1 ≤ d ≤ X : d ∈ B} ≤ C * X ^ (1 - δ)`. -/
theorem prop_46_2_existence_of_good_prime {P B : Set ℕ}
    (hP : ¬ Summable (fun d : P => ((d : ℕ) : ℝ)⁻¹))
    (hB_bound : ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (· ∈ B)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)) :
    ∃ d ∈ P, d ∉ B := by
  rcases hB_bound with ⟨C, hC, δ, hδ, hcard⟩
  exact prop_46_2_bad_prime_avoidance hP (prop_46_2_dyadic_reciprocal_summable hC hδ hcard)

/-! ### 3. Separated Liu Holes (`Parts II–V` vs. Classical `Part VI`) -> `RiemannHypothesis` -/

/-- Cleanly separates the remaining open obligations of Baiying Liu's RH architecture
(`arXiv:2611.38136v1`, §§46–47) for modulus `q0`, prime class `P`, and subtraction
constants `c_sub`:

- **Classical textbook inputs (`Part VI`):**
  1. `hP_div`: Dirichlet AP divergence `¬ Summable (fun d : P => ((d : ℕ) : ℝ)⁻¹)`.
  2. `prop_46_2_bad_box_and_nonvanishing`: for each `(β, H0)` (`1/2 < β < 1`, `H0 > 0`),
     a single exceptional prime set `B : Set ℕ` together with **both** (a) Markov `J_d` sum
     bounds on every cutoff `(Finset.Icc 1 X).filter (· ∈ B)` yielding a power-saving count
     `C * X ^ (1 - δ)` (`C ≥ 0`, `δ > 0`), **and** (b) `Lemma 46.1` nonvanishing: for any
     good prime `d ∈ P` with `d ∉ B`, one-sided Mellin positivity of
     `liuRemainder q0 (fun n => (legendreSym d n : ℝ)) (c_sub d)` implies
     `riemannZeta s ≠ 0` on `{β < Re s, |Im s| ≤ H0}`.
     *(Corrigendum vs. `RH_LIU_SERNAU_ASSEMBLY_20261201`: bundled (a) and (b) onto the same
     existential set `B` so a proof cannot be blocked by universal quantification over `B = ∅`.)*
- **Liu's `Parts II–V` core:**
  3. `parts_II_to_V_witness`: for each `(β, H0)` and `d ∈ P`, the automorphic, covolume,
     and determinant-index scale witness matching `ReducedLiuCoreHoles`. -/
structure SeparatedLiuHoles (q0 : ℕ) (P : Set ℕ) (c_sub : ℕ → ℝ) : Type where
  hq0 : 0 < q0
  hP_prime : ∀ d ∈ P, d.Prime
  hP_div : ¬ Summable (fun d : P => ((d : ℕ) : ℝ)⁻¹)
  prop_46_2_bad_box_and_nonvanishing :
    ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
      ∃ (B : Set ℕ) (C δ : ℝ),
        0 ≤ C ∧ 0 < δ ∧
        (∀ X : ℕ, 1 ≤ X →
          ∃ (T_X : ℝ) (J_X : ℕ → ℝ),
            0 < T_X ∧
            (∀ d ∈ (Finset.Icc 1 X).filter (· ∈ B), 0 ≤ J_X d ∧ T_X ≤ J_X d) ∧
            T_X⁻¹ * ∑ d ∈ (Finset.Icc 1 X).filter (· ∈ B), J_X d ≤ C * (X : ℝ) ^ (1 - δ)) ∧
        (∀ d ∈ P, ∀ [Fact d.Prime], d ∉ B →
          ∀ C_pos : ℝ, 0 ≤ C_pos →
            (∀ x > (1 : ℝ),
              0 ≤ (-1 : ℝ) * (x * liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (c_sub d) x) *
                x ^ (-β) + C_pos) →
            ∀ s : ℂ, β < s.re → |s.im| ≤ H0 → riemannZeta s ≠ 0)
  parts_II_to_V_witness :
    ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
      ∀ d ∈ P, ∀ [Fact d.Prime],
        ∃ ε φ X0 : ℝ,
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
              R = a * v * (liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (c_sub d) (Nat.floor y : ℝ) - R_q0_x1) +
                  a * u * R_1_x1 ∧
              0 < a ∧ 0 < v ∧ 0 < m ∧ 0 ≤ u ∧ u / v ≤ Real.log b_p ∧ f = φ * u ∧
              Real.log b_p ≤ 2 * (Nat.floor y : ℝ) ^ ε ∧
              Real.sqrt (Nat.floor y : ℝ) ≤ m ∧
              |R_q0_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ) ∧
              |R_1_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ))

/-- Master closure theorem dispatching `SeparatedLiuHoles` via Markov bad-prime
counting (`prop_46_2_markov_bad_count`), dyadic-shell good-prime avoidance
(`prop_46_2_existence_of_good_prime`), and `EllipticPrimeRoles.rh_of_legendre_liu_core`
directly to Mathlib's `RiemannHypothesis`. -/
theorem rh_of_separated_liu_holes {q0 : ℕ} {P : Set ℕ} {c_sub : ℕ → ℝ}
    (h : SeparatedLiuHoles q0 P c_sub) :
    RiemannHypothesis := by
  let d_of : ℕ → ℕ := fun k => if k.Prime then k else 2
  have : ∀ k : ℕ, Fact (d_of k).Prime := fun k => ⟨by
    dsimp [d_of]
    split_ifs with hk
    · exact hk
    · exact Nat.prime_two⟩
  refine rh_of_legendre_liu_core (q0 := q0) (d_of := d_of) (c_sub := c_sub) ⟨h.hq0, ?_, ?_⟩
  · intro d n
    exact abs_legendreSym_le_one (d_of d) (n : ℤ)
  · intro β H0 hβ_gt hβ_lt hH0
    obtain ⟨B, C, δ, hC, hδ, hmarkov, hnonvan⟩ :=
      h.prop_46_2_bad_box_and_nonvanishing β H0 hβ_gt hβ_lt hH0
    have hB_card : ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (· ∈ B)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
      intro X hX
      obtain ⟨T_X, J_X, hT, hJ, hsum_le⟩ := hmarkov X hX
      have hmc := prop_46_2_markov_bad_count hT (fun d hd => (hJ d hd).1) (fun d hd => (hJ d hd).2)
      exact hmc.trans hsum_le
    obtain ⟨d, hdP, hdB⟩ :=
      prop_46_2_existence_of_good_prime h.hP_div ⟨C, hC, δ, hδ, hB_card⟩
    have hd_prime : d.Prime := h.hP_prime d hdP
    have : Fact d.Prime := ⟨hd_prime⟩
    have hd_eq : d_of d = d := by
      dsimp [d_of]
      simp [hd_prime]
    obtain ⟨ε, φ, X0, hε_pos, hε_top, hexp_lt, hφ, hX0_ge2, hdom, hint⟩ :=
      h.parts_II_to_V_witness β H0 hβ_gt hβ_lt hH0 d hdP
    refine ⟨d, ε, φ, X0, hε_pos, hε_top, hexp_lt, hφ, hX0_ge2, hdom, ?_, ?_⟩
    · intro y hy
      simpa only [hd_eq] using hint y hy
    · intro C_pos hC_pos hpos s hs_re hs_im
      have hpos' : ∀ x > (1 : ℝ),
          0 ≤ (-1 : ℝ) * (x * liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (c_sub d) x) *
            x ^ (-β) + C_pos := by
        simpa only [hd_eq] using hpos
      exact hnonvan d hdP hdB C_pos hC_pos hpos' s hs_re hs_im

end RHAssembly.PartVI.MellinBox
