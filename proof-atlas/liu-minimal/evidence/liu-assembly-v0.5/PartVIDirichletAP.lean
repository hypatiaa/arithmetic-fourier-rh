import PartVIProp46_2
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Liu (arXiv:2611.38136v1) §46.2: Formal Discharge of `DirichletAPReciprocalDivergence`

Proves unconditionally (with zero RH or GRH assumptions) that for any positive modulus `q0`
and coprime residue `d0`, the sum of reciprocals of primes `d ≡ d0 (mod q0)` diverges:

  `DirichletAPReciprocalDivergence q0 d0 : ¬ Summable (fun d : LiuPrimeClass q0 d0 => ((d : ℕ) : ℝ)⁻¹)`

Using Mathlib's unconditional `ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound`
and `ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div`, integrating the prime
logarithmic-derivative lower bound on `(s, 2]` for `1 < s < 2` gives a `(q0.totient)⁻¹ * (-log (s - 1))`
lower bound bounded above by `K + ∑' d, d⁻¹`, contradiction as `s → 1⁺`.

Combines with `PartVIProp46_2.rh_of_liu_part_vi_with_proved_prop_46_2` to close 100% of Part VI in
`rh_of_liu_parts_II_to_V_only`.
-/

namespace RHAssembly.PartVI.DirichletAP

open Complex MeasureTheory Set Finset Filter Topology ArithmeticFunction DirichletCharacter LSeries
open RHAssembly RHAssembly.LiuSpine RHAssembly.PartVI RHAssembly.PartVI.AnalyticBridge
  RHAssembly.PartVI.Prop46_2

private lemma hasDerivAt_neg_nat_rpow {n : ℕ} (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun t : ℝ => -((n : ℝ) ^ (-t))) (Real.log (n : ℝ) * (n : ℝ) ^ (-x)) x := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) ^ (-t))
      (Real.log (n : ℝ) * (-1) * (n : ℝ) ^ (-x)) x :=
    HasDerivAt.const_rpow hpos (hasDerivAt_neg x)
  convert h1.neg using 1
  ring

/-- **Unconditional Dirichlet AP Prime-Reciprocal Divergence (`[52, Cor 4.12(c)]`,
Liu `Prop 46.2` p. 549):** for `0 < q0` and `Nat.Coprime d0 q0`, the reciprocals of primes in
`LiuPrimeClass q0 d0` are not summable. Uses zero RH or GRH assumptions. -/
theorem dirichlet_ap_reciprocal_divergence {q0 d0 : ℕ}
    (hq0 : 0 < q0) (hcop : Nat.Coprime d0 q0) :
    DirichletAPReciprocalDivergence q0 d0 := by
  intro hsum
  have : NeZero q0 := ⟨hq0.ne'⟩
  let a : ZMod q0 := (d0 : ZMod q0)
  have ha : IsUnit a := (ZMod.isUnit_iff_coprime d0 q0).mpr hcop
  have hset : LiuPrimeClass q0 d0 = {n : ℕ | n.Prime ∧ (n : ZMod q0) = a} := by
    ext n
    change n.Prime ∧ n % q0 = d0 % q0 ↔ n.Prime ∧ (n : ZMod q0) = (d0 : ZMod q0)
    rw [ZMod.natCast_eq_natCast_iff']
  let g : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q0) = a then (n : ℝ)⁻¹ else 0
  have hg_ind : g = {n : ℕ | n.Prime ∧ (n : ZMod q0) = a}.indicator (fun n : ℕ => ((n : ℝ)⁻¹)) := by
    ext n
    simp [g, Set.indicator_apply]
  have hsum' : Summable (fun d : {n : ℕ | n.Prime ∧ (n : ZMod q0) = a} => ((d : ℕ) : ℝ)⁻¹) := by
    change Summable (fun d : LiuPrimeClass q0 d0 => ((d : ℕ) : ℝ)⁻¹) at hsum
    rw [hset] at hsum
    exact hsum
  have hg_sum : Summable g := by
    rw [hg_ind]
    exact summable_subtype_iff_indicator.mp hsum'
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    dsimp only [g]
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  have h_np_sum : Summable fun n : ℕ =>
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) :=
    ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let C_np : ℝ := ∑' n : ℕ,
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  let K : ℝ := max 0 (C + C_np)
  have hK_nn : 0 ≤ K := le_max_left 0 _
  let f : ℕ → ℝ → ℝ := fun n x =>
    (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x
  have hf_nn : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ f n x := by
    intro n x
    refine div_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) x)
    split_ifs
    · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
    · exact le_rfl
  have hf_sum : ∀ x ∈ Set.Ioc (1 : ℝ) 2, Summable fun n : ℕ => f n x := by
    intro x hx
    have h_rc : Summable fun n : ℕ =>
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x :=
      summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
          (mod_cast hx.1)
    refine h_rc.of_nonneg_of_le (fun n => hf_nn n x) (fun n => ?_)
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) x)
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have h_pt_lower : ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      (q0.totient : ℝ)⁻¹ / (x - 1) ≤ K + ∑' n : ℕ, f n x := by
    intro x hx
    have h_rc : Summable fun n : ℕ =>
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x :=
      summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
          (mod_cast hx.1)
    have h_npx : Summable fun n : ℕ =>
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x := by
      refine h_rc.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      · refine div_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) x)
        split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
      · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) x)
        split_ifs
        · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
        · exact le_rfl
    have hsplit_fun : ∀ n : ℕ,
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x =
          f n x + (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
            (n : ℝ) ^ x := by
      intro n
      dsimp only [f]
      rw [← add_div]
      split_ifs <;> simp
    have htsum_split :
        ∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x =
          (∑' n : ℕ, f n x) +
            ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
              (n : ℝ) ^ x := by
      simp_rw [hsplit_fun]
      exact (hf_sum x hx).tsum_add h_npx
    have h_np_le :
        (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
          (n : ℝ) ^ x) ≤ C_np := by
      refine h_npx.tsum_le_tsum (fun n => ?_) h_np_sum
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · refine div_le_div_of_nonneg_left ?_ (mod_cast hn) ?_
        · split_ifs
          · exact le_rfl
          · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
        · conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
    have hC' := hC hx
    have hKC : C + C_np ≤ K := le_max_right 0 _
    linarith [hC', htsum_split, h_np_le, hKC]
  have h_int_bound : ∀ s ∈ Set.Ioo (1 : ℝ) 2,
      (q0.totient : ℝ)⁻¹ * (-Real.log (s - 1)) ≤ K + ∑' n : ℕ, g n := by
    intro s hs
    have hs1 : 1 < s := hs.1
    have hs2 : s < 2 := hs.2
    have hμ_mono :
        (∫⁻ x in Set.Ioc s 2, ENNReal.ofReal ((q0.totient : ℝ)⁻¹ / (x - 1))) ≤
          ∫⁻ x in Set.Ioc s 2, (ENNReal.ofReal K + ∑' n : ℕ, ENNReal.ofReal (f n x)) := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' : x ∈ Set.Ioc (1 : ℝ) 2 := ⟨lt_trans hs1 hx.1, hx.2⟩
      calc
        ENNReal.ofReal ((q0.totient : ℝ)⁻¹ / (x - 1))
            ≤ ENNReal.ofReal (K + ∑' n : ℕ, f n x) :=
              ENNReal.ofReal_le_ofReal (h_pt_lower x hx')
        _ = ENNReal.ofReal K + ENNReal.ofReal (∑' n : ℕ, f n x) :=
              ENNReal.ofReal_add hK_nn (tsum_nonneg fun n => hf_nn n x)
        _ = ENNReal.ofReal K + ∑' n : ℕ, ENNReal.ofReal (f n x) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun n => hf_nn n x) (hf_sum x hx')]
    have hf_meas : ∀ n : ℕ, AEMeasurable (fun x : ℝ => ENNReal.ofReal (f n x))
        (volume.restrict (Set.Ioc s 2)) := by
      intro n
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f]
      · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hcont : Continuous (fun x : ℝ => f n x) := by
          dsimp only [f]
          exact continuous_const.div (continuous_const.rpow continuous_id fun _ => Or.inl hpos.ne')
            (fun x => (Real.rpow_pos_of_pos hpos x).ne')
        exact hcont.measurable.ennreal_ofReal.aemeasurable
    have h_rhs_split :
        (∫⁻ x in Set.Ioc s 2, (ENNReal.ofReal K + ∑' n : ℕ, ENNReal.ofReal (f n x))) =
          (∫⁻ _ in Set.Ioc s 2, ENNReal.ofReal K) +
            ∑' n : ℕ, ∫⁻ x in Set.Ioc s 2, ENNReal.ofReal (f n x) := by
      rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_tsum hf_meas]
    have h_const_le : (∫⁻ _ in Set.Ioc s 2, ENNReal.ofReal K) ≤ ENNReal.ofReal K := by
      rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
      have hlen : ENNReal.ofReal (2 - s) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc
        ENNReal.ofReal K * ENNReal.ofReal (2 - s)
            ≤ ENNReal.ofReal K * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = ENNReal.ofReal K := mul_one _
    have h_term_le : ∀ n : ℕ,
        (∫⁻ x in Set.Ioc s 2, ENNReal.ofReal (f n x)) ≤ ENNReal.ofReal (g n) := by
      intro n
      by_cases hn : n.Prime ∧ (n : ZMod q0) = a
      · have hn_pos : 0 < n := hn.1.pos
        have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have h_eq : ∀ x : ℝ, f n x = Real.log (n : ℝ) * (n : ℝ) ^ (-x) := by
          intro x
          dsimp only [f]
          have hn_mem : n ∈ {m : ℕ | (m : ZMod q0) = a} := hn.2
          simp only [hn.1, ↓reduceIte]
          rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_mem hn_mem,
            ArithmeticFunction.vonMangoldt_apply_prime hn.1, div_eq_mul_inv,
            ← Real.rpow_neg hnr_pos.le]
        have hcont : ContinuousOn (fun x : ℝ => f n x) (Set.Icc s 2) := by
          simp_rw [h_eq]
          exact (continuous_const.mul
            (continuous_const.rpow continuous_neg fun _ => Or.inl hnr_pos.ne')).continuousOn
        have hint_on : IntegrableOn (fun x : ℝ => f n x) (Set.Ioc s 2) :=
          hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have h_ae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc s 2)] fun x => f n x :=
          Filter.Eventually.of_forall fun x => hf_nn n x
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on h_ae_nn,
          ← intervalIntegral.integral_of_le hs2.le]
        have hderiv : ∀ x ∈ Set.uIcc s 2,
            HasDerivAt (fun t : ℝ => -((n : ℝ) ^ (-t))) (f n x) x := by
          intro x _
          rw [h_eq x]
          exact hasDerivAt_neg_nat_rpow hn_pos x
        have h_ftc : (∫ x in s..2, f n x) =
            -((n : ℝ) ^ (-2 : ℝ)) - (-((n : ℝ) ^ (-s))) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont.intervalIntegrable_of_Icc hs2.le)
        have h_le_g : (∫ x in s..2, f n x) ≤ g n := by
          rw [h_ftc]
          have h2_nn : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hnr_pos.le (-2)
          have hns_le : (n : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.1.one_lt.le) (by linarith)
          have hg_eq : g n = (n : ℝ) ^ (-1 : ℝ) := by
            simp only [g, hn, and_self, ↓reduceIte, Real.rpow_neg_one]
          rw [hg_eq]
          linarith
        exact ENNReal.ofReal_le_ofReal h_le_g
      · have hf_zero : ∀ x : ℝ, f n x = 0 := by
          intro x
          dsimp only [f]
          by_cases hnp : n.Prime
          · have hna : n ∉ {m : ℕ | (m : ZMod q0) = a} := fun h => hn ⟨hnp, h⟩
            simp only [hnp, ↓reduceIte]
            rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem hna,
              zero_div]
          · simp [hnp]
        simp_rw [hf_zero, ENNReal.ofReal_zero]
        simp
    have h_tsum_le :
        (∑' n : ℕ, ∫⁻ x in Set.Ioc s 2, ENNReal.ofReal (f n x)) ≤
          ENNReal.ofReal (∑' n : ℕ, g n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
      exact ENNReal.tsum_le_tsum h_term_le
    have h_lhs_eq :
        (∫⁻ x in Set.Ioc s 2, ENNReal.ofReal ((q0.totient : ℝ)⁻¹ / (x - 1))) =
          ENNReal.ofReal ((q0.totient : ℝ)⁻¹ * (-Real.log (s - 1))) := by
      have hcont : ContinuousOn (fun x : ℝ => (q0.totient : ℝ)⁻¹ / (x - 1)) (Set.Icc s 2) := by
        refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx => ?_
        have hx1 : 1 < x := lt_of_lt_of_le hs1 hx.1
        linarith
      have hint_on : IntegrableOn (fun x : ℝ => (q0.totient : ℝ)⁻¹ / (x - 1)) (Set.Ioc s 2) :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have h_ae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc s 2)]
          fun x : ℝ => (q0.totient : ℝ)⁻¹ / (x - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx1 : 0 < x - 1 := sub_pos.mpr (lt_trans hs1 hx.1)
        positivity
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on h_ae_nn,
        ← intervalIntegral.integral_of_le hs2.le]
      have h_calc : (∫ x in s..2, (q0.totient : ℝ)⁻¹ / (x - 1)) =
          (q0.totient : ℝ)⁻¹ * (-Real.log (s - 1)) := by
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ => u⁻¹) 1,
          integral_inv_of_pos (sub_pos.mpr hs1) (by norm_num : (0 : ℝ) < 2 - 1)]
        congr 1
        rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.log_div one_ne_zero (sub_ne_zero.mpr hs1.ne'),
          Real.log_one, zero_sub]
      rw [h_calc]
    have h_enn :
        ENNReal.ofReal ((q0.totient : ℝ)⁻¹ * (-Real.log (s - 1))) ≤
          ENNReal.ofReal (K + ∑' n : ℕ, g n) := by
      calc
        ENNReal.ofReal ((q0.totient : ℝ)⁻¹ * (-Real.log (s - 1)))
            = ∫⁻ x in Set.Ioc s 2, ENNReal.ofReal ((q0.totient : ℝ)⁻¹ / (x - 1)) := h_lhs_eq.symm
        _ ≤ ∫⁻ x in Set.Ioc s 2, (ENNReal.ofReal K + ∑' n : ℕ, ENNReal.ofReal (f n x)) := hμ_mono
        _ = (∫⁻ _ in Set.Ioc s 2, ENNReal.ofReal K) +
              ∑' n : ℕ, ∫⁻ x in Set.Ioc s 2, ENNReal.ofReal (f n x) := h_rhs_split
        _ ≤ ENNReal.ofReal K + ENNReal.ofReal (∑' n : ℕ, g n) :=
              add_le_add h_const_le h_tsum_le
        _ = ENNReal.ofReal (K + ∑' n : ℕ, g n) :=
              (ENNReal.ofReal_add hK_nn (tsum_nonneg hg_nn)).symm
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hK_nn (tsum_nonneg hg_nn))).mp h_enn
  have hphi_pos : (0 : ℝ) < (q0.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq0
  let M : ℝ := (q0.totient : ℝ) * (K + ∑' n : ℕ, g n + 1)
  have hM_pos : 0 < M := by
    dsimp only [M]
    have hg_tsum_nn : 0 ≤ ∑' n : ℕ, g n := tsum_nonneg hg_nn
    have h_kg : 0 < K + ∑' n : ℕ, g n + 1 := by linarith
    exact mul_pos hphi_pos h_kg
  let s : ℝ := 1 + Real.exp (-M)
  have hs_mem : s ∈ Set.Ioo (1 : ℝ) 2 := by
    refine ⟨by linarith [Real.exp_pos (-M)], ?_⟩
    have hexp_lt1 : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hbound := h_int_bound s hs_mem
  have hlog_eq : -Real.log (s - 1) = M := by
    dsimp only [s]
    rw [add_sub_cancel_left, Real.log_exp, neg_neg]
  rw [hlog_eq] at hbound
  have h_eval : (q0.totient : ℝ)⁻¹ * M = K + ∑' n : ℕ, g n + 1 := by
    dsimp only [M]
    rw [← mul_assoc, inv_mul_cancel₀ hphi_pos.ne', one_mul]
  linarith

/-- Unconditional `DirichletAPReciprocalDivergence` from `LiuModulusHyp`. -/
theorem dirichlet_ap_reciprocal_divergence_of_liu_modulus {q0 d0 : ℕ}
    (hmod : LiuModulusHyp q0 d0) :
    DirichletAPReciprocalDivergence q0 d0 :=
  dirichlet_ap_reciprocal_divergence hmod.1 hmod.2.2.2

/-- **Full Part VI Closure (`RiemannHypothesis` from Parts II–V only):**
Discharges BOTH analytic Part VI obligations (`Prop46_2_BadTwistCountObligation` via
`PartVIProp46_2` and `DirichletAPReciprocalDivergence` via `dirichlet_ap_reciprocal_divergence`)
without RH or GRH assumptions, leaving only the Parts II–V witness `hPartsII_V`. -/
theorem rh_of_liu_parts_II_to_V_only {q0 d0 : ℕ}
    (hmod : LiuModulusHyp q0 d0) [NeZero q0]
    (hPartsII_V :
      ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
        ∀ d ∈ LiuPrimeClass q0 d0, ∀ [Fact d.Prime],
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
                R = a * v * (liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (liuCSub q0 d) (Nat.floor y : ℝ) - R_q0_x1) +
                    a * u * R_1_x1 ∧
                0 < a ∧ 0 < v ∧ 0 < m ∧ 0 ≤ u ∧ u / v ≤ Real.log b_p ∧ f = φ * u ∧
                Real.log b_p ≤ 2 * (Nat.floor y : ℝ) ^ ε ∧
                Real.sqrt (Nat.floor y : ℝ) ≤ m ∧
                |R_q0_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ) ∧
                |R_1_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ))) :
    RiemannHypothesis :=
  rh_of_liu_part_vi_with_proved_prop_46_2 hmod
    (dirichlet_ap_reciprocal_divergence_of_liu_modulus hmod) hPartsII_V

/-- Canonical `q0 = 18480, d0 = 9239` unconditional Dirichlet AP prime-reciprocal divergence. -/
theorem dirichlet_ap_reciprocal_divergence_18480 :
    DirichletAPReciprocalDivergence 18480 9239 :=
  dirichlet_ap_reciprocal_divergence_of_liu_modulus liu_modulus_hyp_18480

/-- **Canonical Full Part VI Closure (`q0 = 18480, d0 = 9239`):**
Routes directly from the literal Parts II–V witness hypothesis on `LiuPrimeClass 18480 9239`
to `RiemannHypothesis`, with zero `Prop46_2` or Dirichlet divergence hypotheses remaining. -/
theorem rh_of_liu_18480_parts_II_to_V_only
    (hPartsII_V :
      ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
        ∀ d ∈ LiuPrimeClass 18480 9239, ∀ [Fact d.Prime],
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
                R = a * v * (liuRemainder 18480 (fun n => (legendreSym d (n : ℤ) : ℝ)) (liuCSub 18480 d) (Nat.floor y : ℝ) - R_q0_x1) +
                    a * u * R_1_x1 ∧
                0 < a ∧ 0 < v ∧ 0 < m ∧ 0 ≤ u ∧ u / v ≤ Real.log b_p ∧ f = φ * u ∧
                Real.log b_p ≤ 2 * (Nat.floor y : ℝ) ^ ε ∧
                Real.sqrt (Nat.floor y : ℝ) ≤ m ∧
                |R_q0_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ) ∧
                |R_1_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ))) :
    RiemannHypothesis :=
  rh_of_liu_parts_II_to_V_only liu_modulus_hyp_18480 hPartsII_V

end RHAssembly.PartVI.DirichletAP
