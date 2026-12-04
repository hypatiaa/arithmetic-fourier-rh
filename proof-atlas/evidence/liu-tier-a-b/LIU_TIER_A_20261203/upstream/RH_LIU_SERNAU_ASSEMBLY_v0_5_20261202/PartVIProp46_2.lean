import PartVIAnalyticBridge
import PartVIProp46_2_Theta
import PartVIProp46_2_ThreeLines
import PartVIProp46_2_MeanSquare
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Liu (arXiv:2611.38136v1) §46.2: Discharging `Prop46_2_BadTwistCountObligation`

Assembles the theta-integral lower bound (`PartVIProp46_2_ThreeLines.zero_in_box_implies_J_gt`),
twisted L-function zero transfer (`PartVIProp46_2_Theta.LFunction_twistChar_eq_zero_iff_primTwist`),
and Pólya–Vinogradov mean-square upper bound (`PartVIProp46_2_MeanSquare.sum_liuJ_primes_le`)
to prove `Prop46_2_BadTwistCountObligation q0 d0` for all `q0 [NeZero q0]` and `d0`,
with explicit saving `δ = (β - 1 / 2) / 12 > 0`, and derives the conditional bridge
`rh_of_liu_part_vi_with_proved_prop_46_2`.
-/

namespace RHAssembly.PartVI.Prop46_2

open RHAssembly RHAssembly.LiuSpine RHAssembly.PartVI RHAssembly.PartVI.AnalyticBridge

private lemma card_divisors_le_self {q0 : ℕ} (hq0 : q0 ≠ 0) : q0.divisors.card ≤ q0 := by
  have hsub : q0.divisors ⊆ Finset.Icc 1 q0 := by
    intro a ha
    rw [Nat.mem_divisors] at ha
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos ha.1 (Nat.pos_of_ne_zero hq0),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) ha.1⟩
  exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])

private lemma odd_prime_mod_eight_mem {d : ℕ} (hd : d.Prime) (hd2 : d ≠ 2) :
    d % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
  have hd_odd : d % 2 = 1 := hd.eq_two_or_odd.resolve_left hd2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Discharges `Prop46_2_BadTwistCountObligation q0 d0` unconditionally with `δ = (β - 1 / 2) / 12`. -/
theorem prop_46_2_bad_twist_count_obligation (q0 d0 : ℕ) [NeZero q0] :
    Prop46_2_BadTwistCountObligation q0 d0 := by
  classical
  intro β H0 hβ_gt hβ_lt hH0
  obtain ⟨c_box, hc_box, hbox⟩ := zero_in_box_implies_J_gt hβ_gt hβ_lt hH0
  let ε : ℝ := (β - 1 / 2) / 3
  let η : ℝ := ε / 4
  let δ : ℝ := (β - 1 / 2) / 12
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hδ_eq : δ = η := by dsimp only [δ, η, ε]; ring
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have h1_sub_δ_nn : 0 ≤ 1 - δ := by dsimp only [δ]; linarith
  let C_pair : ℝ := ((550 * (1 + Real.sqrt (q0 : ℝ)) + 3) * (1 + η⁻¹) ^ 2) / c_box
  have hC_pair_nn : 0 ≤ C_pair := by dsimp only [C_pair]; positivity
  let C : ℝ := (1 + (q0 : ℝ)) + (Fintype.card (DirichletCharacter ℂ q0) : ℝ) * 4 * C_pair
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, δ, hC_nn, hδ_pos, fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hq0_pos_nat : 1 ≤ q0 := Nat.pos_of_ne_zero (NeZero.ne q0)
  have hq01 : (1 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq0_pos_nat
  let T_an : ℝ := Real.sqrt ((q0 : ℝ) * (X : ℝ))
  have hT_ge1 : 1 ≤ T_an := by
    dsimp only [T_an]
    exact Real.one_le_sqrt.mpr (by nlinarith)
  have hT_pos : 0 < T_an := lt_of_lt_of_le zero_lt_one hT_ge1
  let S : DirichletCharacter ℂ q0 → ℕ → Finset ℕ := fun χ r =>
    (Finset.Icc 1 X).filter (fun d =>
      d % 8 = r ∧ d ≠ 2 ∧ ¬ d ∣ q0 ∧
        ∃ (hd : d.Prime),
          let _ : Fact d.Prime := ⟨hd⟩
          let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hd.ne_zero⟩
          ∃ s0 : ℂ, β ≤ s0.re ∧ |s0.im| ≤ H0 ∧ DirichletCharacter.LFunction (twistChar q0 d χ) s0 = 0)
  have h_pair_bound : ∀ (χ : DirichletCharacter ℂ q0) (r : ℕ),
      r ∈ ({1, 3, 5, 7} : Finset ℕ) →
      ((S χ r).card : ℝ) ≤ C_pair * (X : ℝ) ^ (1 - δ) := by
    intro χ r hr
    have h_lower_term : ∀ d ∈ S χ r,
        c_box * T_an ^ ε ≤
          (if hd : d.Prime then
            let _ : Fact d.Prime := ⟨hd⟩
            let _ : NeZero (χ.conductor * d) :=
              ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hd.ne_zero⟩
            liuJ (χ.conductor * d) (primTwist q0 d χ) T_an else 0) + 3 := by
      intro d hdS
      rw [Finset.mem_filter] at hdS
      rcases hdS with ⟨hd_Icc, _, hd2, hndvd, hd_prime, s0, hs_re, hs_im, hL0⟩
      rw [Finset.mem_Icc] at hd_Icc
      have hd_cop : Nat.Coprime d q0 := hd_prime.coprime_iff_not_dvd.mpr hndvd
      let _ : Fact d.Prime := ⟨hd_prime⟩
      let _ : NeZero (χ.conductor * d) :=
        ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hd_prime.ne_zero⟩
      simp only [hd_prime, ↓reduceDIte]
      have hs_pos : 0 < s0.re := lt_of_lt_of_le (by linarith) hs_re
      have hL0' : DirichletCharacter.LFunction (primTwist q0 d χ) s0 = 0 :=
        (LFunction_twistChar_eq_zero_iff_primTwist hd2 hd_cop χ hs_pos).mp hL0
      have hprim : (primTwist q0 d χ).IsPrimitive := primTwist_isPrimitive hd2 hd_cop χ
      have hQ_gt1 : 1 < χ.conductor * d := primTwist_one_lt_level χ
      have hc_le_q0 : χ.conductor ≤ q0 :=
        Nat.le_of_dvd hq0_pos_nat χ.conductor_dvd_level
      have hQ_le : ((χ.conductor * d : ℕ) : ℝ) ≤ (q0 : ℝ) * (X : ℝ) := by
        exact_mod_cast Nat.mul_le_mul hc_le_q0 hd_Icc.2
      have hQ_pos : (0 : ℝ) < ((χ.conductor * d : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (χ.conductor * d))
      have hinv_le : T_an⁻¹ ≤ ((χ.conductor * d : ℕ) : ℝ) ^ (-1 / 2 : ℝ) := by
        have hsqrt_le : Real.sqrt ((χ.conductor * d : ℕ) : ℝ) ≤ T_an :=
          Real.sqrt_le_sqrt hQ_le
        have hsqrt_pos : 0 < Real.sqrt ((χ.conductor * d : ℕ) : ℝ) :=
          Real.sqrt_pos.mpr hQ_pos
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hQ_pos.le,
          ← Real.sqrt_eq_rpow]
        exact inv_anti₀ hsqrt_pos hsqrt_le
      simpa only [ε] using
        hbox (χ.conductor * d) hQ_gt1 (primTwist q0 d χ) hprim T_an hT_ge1 hinv_le
          ⟨s0, hs_re, hs_im, hL0'⟩
    have h_sum_lower :
        c_box * T_an ^ ε * ((S χ r).card : ℝ) ≤
          (∑ d ∈ S χ r, (if hd : d.Prime then
            let _ : Fact d.Prime := ⟨hd⟩
            let _ : NeZero (χ.conductor * d) :=
              ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hd.ne_zero⟩
            liuJ (χ.conductor * d) (primTwist q0 d χ) T_an else 0)) + 3 * (X : ℝ) := by
      have hsum_ineq :
          ∑ _d ∈ S χ r, c_box * T_an ^ ε ≤
            ∑ d ∈ S χ r, ((if hd : d.Prime then
              let _ : Fact d.Prime := ⟨hd⟩
              let _ : NeZero (χ.conductor * d) :=
                ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hd.ne_zero⟩
              liuJ (χ.conductor * d) (primTwist q0 d χ) T_an else 0) + 3) :=
        Finset.sum_le_sum h_lower_term
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((S χ r).card : ℝ),
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_ineq
      have hcard_le : ((S χ r).card : ℝ) ≤ (X : ℝ) := by
        have hsub : S χ r ⊆ Finset.Icc 1 X := Finset.filter_subset _ _
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      linarith
    have hS_cond : ∀ d ∈ S χ r,
        d ∈ Finset.Icc 1 X ∧ d.Prime ∧ d % 8 = r ∧ d ≠ 2 ∧ ¬ d ∣ q0 := by
      intro d hdS
      rw [Finset.mem_filter] at hdS
      exact ⟨hdS.1, hdS.2.2.2.2.1, hdS.2.1, hdS.2.2.1, hdS.2.2.2.1⟩
    have h_sum_upper := sum_liuJ_primes_le χ hr X hX hT_ge1 (S χ r) hS_cond
    let L : ℝ := (1 + η⁻¹) * T_an ^ η
    have hTη_ge1 : 1 ≤ T_an ^ η := Real.one_le_rpow hT_ge1 hη_pos.le
    have hL_ge1 : 1 ≤ L := by
      dsimp only [L]
      nlinarith [inv_pos.mpr hη_pos]
    have hL_sq_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
    have hlog_le_L : 1 + Real.log T_an ≤ L := by
      have hlog := Real.log_le_rpow_div hT_pos.le hη_pos
      rw [div_eq_inv_mul] at hlog
      dsimp only [L]
      linarith
    have hsqrt_T_eq : Real.sqrt (X : ℝ) * T_an = Real.sqrt (q0 : ℝ) * (X : ℝ) := by
      calc
        Real.sqrt (X : ℝ) * T_an
            = Real.sqrt (X : ℝ) * (Real.sqrt (q0 : ℝ) * Real.sqrt (X : ℝ)) := by
              dsimp only [T_an]; rw [Real.sqrt_mul (Nat.cast_nonneg q0)]
        _ = Real.sqrt (q0 : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        _ = Real.sqrt (q0 : ℝ) * (X : ℝ) := by rw [Real.mul_self_sqrt hX_pos.le]
    have hL_sq_eq : L ^ 2 = (1 + η⁻¹) ^ 2 * T_an ^ (ε / 2) := by
      dsimp only [L]
      rw [mul_pow, ← Real.rpow_natCast (T_an ^ η) 2, ← Real.rpow_mul hT_pos.le]
      congr 2
      dsimp only [η]
      norm_num; ring
    have h_comb :
        c_box * T_an ^ ε * ((S χ r).card : ℝ) ≤
          (550 * (1 + Real.sqrt (q0 : ℝ)) + 3) * (1 + η⁻¹) ^ 2 * (X : ℝ) * T_an ^ (ε / 2) := by
      have hL_nn : 0 ≤ L := zero_le_one.trans hL_ge1
      have h1 : 550 * (1 + Real.log T_an) * ((X : ℝ) * (1 + Real.log T_an) + Real.sqrt (X : ℝ) * T_an) +
            3 * (X : ℝ) ≤
          550 * L * ((X : ℝ) * L + Real.sqrt (q0 : ℝ) * (X : ℝ) * L) + 3 * (X : ℝ) * L ^ 2 := by
        rw [hsqrt_T_eq]
        have hsqrt_q_le : Real.sqrt (q0 : ℝ) * (X : ℝ) ≤ Real.sqrt (q0 : ℝ) * (X : ℝ) * L :=
          le_mul_of_one_le_right (by positivity) hL_ge1
        have h3_le : 3 * (X : ℝ) ≤ 3 * (X : ℝ) * L ^ 2 :=
          le_mul_of_one_le_right (by positivity) hL_sq_ge1
        have hlog_nn : 0 ≤ 1 + Real.log T_an := add_nonneg zero_le_one (Real.log_nonneg hT_ge1)
        gcongr
      calc
        c_box * T_an ^ ε * ((S χ r).card : ℝ)
            ≤ (∑ d ∈ S χ r, (if hd : d.Prime then
                let _ : Fact d.Prime := ⟨hd⟩
                let _ : NeZero (χ.conductor * d) :=
                  ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hd.ne_zero⟩
                liuJ (χ.conductor * d) (primTwist q0 d χ) T_an else 0)) + 3 * (X : ℝ) := h_sum_lower
        _ ≤ 550 * (1 + Real.log T_an) * ((X : ℝ) * (1 + Real.log T_an) + Real.sqrt (X : ℝ) * T_an) +
              3 * (X : ℝ) := add_le_add h_sum_upper le_rfl
        _ ≤ 550 * L * ((X : ℝ) * L + Real.sqrt (q0 : ℝ) * (X : ℝ) * L) + 3 * (X : ℝ) * L ^ 2 := h1
        _ = (550 * (1 + Real.sqrt (q0 : ℝ)) + 3) * (X : ℝ) * L ^ 2 := by ring
        _ = (550 * (1 + Real.sqrt (q0 : ℝ)) + 3) * (1 + η⁻¹) ^ 2 * (X : ℝ) * T_an ^ (ε / 2) := by
              rw [hL_sq_eq]; ring
    have hTε_split : T_an ^ ε = T_an ^ (ε / 2) * T_an ^ (ε / 2) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hT_half_pos : 0 < T_an ^ (ε / 2) := Real.rpow_pos_of_pos hT_pos _
    have h_div : ((S χ r).card : ℝ) ≤ C_pair * (X : ℝ) * (T_an ^ (ε / 2))⁻¹ := by
      have h_mul : c_box * T_an ^ (ε / 2) * ((S χ r).card : ℝ) ≤
          (550 * (1 + Real.sqrt (q0 : ℝ)) + 3) * (1 + η⁻¹) ^ 2 * (X : ℝ) := by
        have h_mul_half : (c_box * T_an ^ (ε / 2) * ((S χ r).card : ℝ)) * T_an ^ (ε / 2) ≤
            ((550 * (1 + Real.sqrt (q0 : ℝ)) + 3) * (1 + η⁻¹) ^ 2 * (X : ℝ)) * T_an ^ (ε / 2) := by
          calc
            (c_box * T_an ^ (ε / 2) * ((S χ r).card : ℝ)) * T_an ^ (ε / 2)
                = c_box * (T_an ^ (ε / 2) * T_an ^ (ε / 2)) * ((S χ r).card : ℝ) := by ring
            _ = c_box * T_an ^ ε * ((S χ r).card : ℝ) := by rw [← hTε_split]
            _ ≤ (550 * (1 + Real.sqrt (q0 : ℝ)) + 3) * (1 + η⁻¹) ^ 2 * (X : ℝ) * T_an ^ (ε / 2) := h_comb
        exact le_of_mul_le_mul_right h_mul_half hT_half_pos
      have hden_pos : 0 < c_box * T_an ^ (ε / 2) := mul_pos hc_box hT_half_pos
      have hdiv' : ((S χ r).card : ℝ) ≤
          ((550 * (1 + Real.sqrt (q0 : ℝ)) + 3) * (1 + η⁻¹) ^ 2 * (X : ℝ)) / (c_box * T_an ^ (ε / 2)) :=
        (le_div_iff₀' hden_pos).mpr h_mul
      calc
        ((S χ r).card : ℝ)
            ≤ ((550 * (1 + Real.sqrt (q0 : ℝ)) + 3) * (1 + η⁻¹) ^ 2 * (X : ℝ)) /
                (c_box * T_an ^ (ε / 2)) := hdiv'
        _ = C_pair * (X : ℝ) * (T_an ^ (ε / 2))⁻¹ := by
              dsimp only [C_pair]; ring
    have hX_le_T : Real.sqrt (X : ℝ) ≤ T_an := by
      dsimp only [T_an]
      exact Real.sqrt_le_sqrt (le_mul_of_one_le_left hX_pos.le hq01)
    have hXδ_le : (X : ℝ) ^ δ ≤ T_an ^ (ε / 2) := by
      have hrp : ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (ε / 2) ≤ T_an ^ (ε / 2) := by
        apply Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _)
        · rw [← Real.sqrt_eq_rpow]; exact hX_le_T
        · positivity
      rw [← Real.rpow_mul hX_pos.le] at hrp
      simpa only [show (1 / 2 : ℝ) * (ε / 2) = δ by dsimp only [ε, δ]; ring] using hrp
    have h_inv_le : (T_an ^ (ε / 2))⁻¹ ≤ (X : ℝ) ^ (-δ) := by
      rw [Real.rpow_neg hX_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hX_pos _) hXδ_le
    calc
      ((S χ r).card : ℝ)
          ≤ C_pair * (X : ℝ) * (T_an ^ (ε / 2))⁻¹ := h_div
      _ ≤ C_pair * (X : ℝ) * (X : ℝ) ^ (-δ) := by gcongr
      _ = C_pair * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-δ)) := by rw [Real.rpow_one]; ring
      _ = C_pair * (X : ℝ) ^ (1 - δ) := by
            rw [← Real.rpow_add hX_pos, sub_eq_add_neg]
  let badFinset : Finset ℕ := (Finset.Icc 1 X).filter (· ∈ BadTwistBox q0 d0 β H0)
  let smallBad : Finset ℕ := {2} ∪ q0.divisors
  let pairGrid : Finset (DirichletCharacter ℂ q0 × ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ q0)) ×ˢ ({1, 3, 5, 7} : Finset ℕ)
  let bigBad : Finset ℕ := pairGrid.biUnion (fun p => S p.1 p.2)
  have h_cover : badFinset ⊆ smallBad ∪ bigBad := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rcases hd with ⟨hd_Icc, ⟨_hd_class, hd_prime, χ, s0, hs_re, hs_im, hL0⟩⟩
    rw [Finset.mem_union]
    by_cases h_small : d = 2 ∨ d ∣ q0
    · left
      rcases h_small with rfl | hd_dvd
      · simp [smallBad]
      · simp [smallBad, Nat.mem_divisors, hd_dvd, NeZero.ne q0]
    · right
      push Not at h_small
      rw [Finset.mem_biUnion]
      refine ⟨(χ, d % 8), Finset.mem_product.mpr ⟨Finset.mem_univ χ, odd_prime_mod_eight_mem hd_prime h_small.1⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hd_Icc, rfl, h_small.1, h_small.2, hd_prime, s0, hs_re, hs_im, hL0⟩
  have h_small_card : (smallBad.card : ℝ) ≤ (1 + (q0 : ℝ)) * (X : ℝ) ^ (1 - δ) := by
    have hcard_nat : smallBad.card ≤ 1 + q0 := by
      calc
        smallBad.card ≤ ({2} : Finset ℕ).card + q0.divisors.card := Finset.card_union_le _ _
        _ ≤ 1 + q0 := by simp [card_divisors_le_self (NeZero.ne q0)]
    have hcard_real : (smallBad.card : ℝ) ≤ 1 + (q0 : ℝ) := by exact_mod_cast hcard_nat
    have hX_pow_ge1 : 1 ≤ (X : ℝ) ^ (1 - δ) := Real.one_le_rpow hX1 h1_sub_δ_nn
    exact hcard_real.trans (le_mul_of_one_le_right (by positivity) hX_pow_ge1)
  have h_big_card :
      (bigBad.card : ℝ) ≤ (Fintype.card (DirichletCharacter ℂ q0) : ℝ) * 4 * C_pair * (X : ℝ) ^ (1 - δ) := by
    have hcard_nat : bigBad.card ≤ ∑ p ∈ pairGrid, (S p.1 p.2).card := Finset.card_biUnion_le
    have hcard_real : (bigBad.card : ℝ) ≤ ∑ p ∈ pairGrid, ((S p.1 p.2).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hsum_le : ∑ p ∈ pairGrid, ((S p.1 p.2).card : ℝ) ≤
        ∑ _p ∈ pairGrid, C_pair * (X : ℝ) ^ (1 - δ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      exact h_pair_bound p.1 p.2 (Finset.mem_product.mp hp).2
    have hgrid_card : pairGrid.card = Fintype.card (DirichletCharacter ℂ q0) * 4 := by
      dsimp only [pairGrid]
      rw [Finset.card_product, Finset.card_univ]
      congr 1
    calc
      (bigBad.card : ℝ) ≤ ∑ p ∈ pairGrid, ((S p.1 p.2).card : ℝ) := hcard_real
      _ ≤ ∑ _p ∈ pairGrid, C_pair * (X : ℝ) ^ (1 - δ) := hsum_le
      _ = (pairGrid.card : ℝ) * (C_pair * (X : ℝ) ^ (1 - δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card (DirichletCharacter ℂ q0) : ℝ) * 4 * C_pair * (X : ℝ) ^ (1 - δ) := by
            rw [hgrid_card]; push_cast; ring
  have h_bad_le : (badFinset.card : ℝ) ≤ (smallBad.card : ℝ) + (bigBad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h_cover).trans (Finset.card_union_le smallBad bigBad)
  calc
    (badFinset.card : ℝ)
        ≤ (smallBad.card : ℝ) + (bigBad.card : ℝ) := h_bad_le
    _ ≤ (1 + (q0 : ℝ)) * (X : ℝ) ^ (1 - δ) +
          (Fintype.card (DirichletCharacter ℂ q0) : ℝ) * 4 * C_pair * (X : ℝ) ^ (1 - δ) :=
          add_le_add h_small_card h_big_card
    _ = C * (X : ℝ) ^ (1 - δ) := by dsimp only [C]; ring

/-- Conditional Part VI + Parts II–V `RiemannHypothesis` bridge with `Prop46_2_BadTwistCountObligation`
discharged unconditionally; keeps `DirichletAPReciprocalDivergence` and `parts_II_to_V_witness`
isolated as explicit hypotheses. -/
theorem rh_of_liu_part_vi_with_proved_prop_46_2 {q0 d0 : ℕ}
    (hmod : LiuModulusHyp q0 d0) [NeZero q0]
    (hP_div : DirichletAPReciprocalDivergence q0 d0)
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
  rh_of_liu_part_vi_bridge hmod hP_div (prop_46_2_bad_twist_count_obligation q0 d0) hPartsII_V

end RHAssembly.PartVI.Prop46_2
