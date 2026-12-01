import Verified
import CovolumeCancellation

/-!
# One-Sided Mellin Positivity Bridge (Baiying Liu Part VI -> RH)

Formalizes the analytic endgame of Baiying Liu, *On a complete written proof
of the Riemann Hypothesis* (`arXiv:2611.38136v1`, 27 Nov 2026; following Sernau [65]
and Alpöge [3]), Section 46 (`Lemma 46.1`, `Proposition 46.2`, pp. 546–549) and
Section 47 (`Theorem 1.1`, p. 550), and bridges it directly into our verified
one-sided Mellin extension infrastructure (`Verified.lean`):
  - `RHConnections.PositiveSummatory.signed_power_mellin_extension`
  - `RHConnections.PoleCompensation.riemannHypothesis_of_right_zero_free`
  - `RHConnections.RieszPrimeMellin.RH_of_one_sided_riesz_bounds`

Key structural comparison recorded in `ATLAS_COMPARISON.md`:
Both Liu's Part VI (`Lemma 46.1`) and our `RieszSignedCriterion.lean` reduce
zero-free rectangles / half-planes to a one-sided upper bound on a weighted Riesz
prime remainder, evaluated through `∫_n^∞ (n⁻¹ - x⁻¹) x⁻ˢ dx = n⁻ˢ / (s(s-1))`.

Attribution:
- Mathematical source: Baiying Liu (`arXiv:2611.38136v1`, §§46–47, Theorem 1.1).
- Reuses verified one-sided Mellin & pole-compensation theorems from `Verified.lean`.
- Formalization workspace preparation for `saphir` (Vision seat).
-/

noncomputable section

open MeasureTheory Set

namespace BaiyingLiu.OneSidedMellinBridge

/-- The fundamental Riesz-Mellin kernel integral used in Liu Lemma 46.1 (p. 547):
`∫_{x > n} (n⁻¹ - x⁻¹) x⁻ˢ dx = n⁻ˢ / (s * (s - 1))` for `0 < n` and `1 < Re(s)`. -/
theorem riesz_mellin_kernel_integral {n : ℝ} (hn : 0 < n) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi n, (((n⁻¹ - x⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ (-s))) =
      (n : ℂ) ^ (-s) / (s * (s - 1)) := by
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hq1 : (-s).re < -1 := by
    simp
    linarith
  have hq2 : (-(s + 1)).re < -1 := by
    simp
    linarith
  have hint1 : IntegrableOn (fun x : ℝ => (n : ℂ)⁻¹ * (x : ℂ) ^ (-s)) (Set.Ioi n) :=
    (integrableOn_Ioi_cpow_of_lt hq1 hn).const_mul _
  have hint2 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Set.Ioi n) :=
    integrableOn_Ioi_cpow_of_lt hq2 hn
  have hrewrite :
      Set.EqOn (fun x : ℝ => (((n⁻¹ - x⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ (-s)))
        (fun x : ℝ => (n : ℂ)⁻¹ * (x : ℂ) ^ (-s) - (x : ℂ) ^ (-(s + 1))) (Set.Ioi n) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hn hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hxpow : (x : ℂ)⁻¹ * (x : ℂ) ^ (-s) = (x : ℂ) ^ (-(s + 1)) := by
      rw [show -(s + 1) = (-1 : ℂ) + (-s) by ring, Complex.cpow_add _ _ hxc, Complex.cpow_neg_one]
    push_cast
    rw [sub_mul, hxpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite, integral_sub hint1 hint2,
    integral_const_mul, integral_Ioi_cpow_of_lt hq1 hn, integral_Ioi_cpow_of_lt hq2 hn]
  have hn_c : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hpow : (n : ℂ) ^ (-(s + 1) + 1) = (n : ℂ) ^ (-s) := by
    congr 1
    ring
  have hpow2 : (n : ℂ)⁻¹ * (n : ℂ) ^ (-s + 1) = (n : ℂ) ^ (-s) := by
    rw [← Complex.cpow_neg_one (n : ℂ), ← Complex.cpow_add _ _ hn_c]
    congr 1
    ring
  rw [hpow, show -s + 1 = -(s - 1) by ring, show -(s + 1) + 1 = -s by ring]
  have hmul : (n : ℂ)⁻¹ * (-(n : ℂ) ^ (-(s - 1)) / -(s - 1)) = (n : ℂ) ^ (-s) / (s - 1) := by
    have hp : (n : ℂ)⁻¹ * (n : ℂ) ^ (-(s - 1)) = (n : ℂ) ^ (-s) := by
      rw [← Complex.cpow_neg_one (n : ℂ), ← Complex.cpow_add _ _ hn_c]
      congr 1
      ring
    rw [div_neg, neg_div, neg_neg, mul_div_assoc', hp]
  rw [hmul]
  field_simp [hs0, hs1]
  ring

/-- Helper converting Liu's eventual tail bound `∀ x ≥ X0, R x ≤ x^(β - 1)`
(plus boundedness `R x ≤ M` on `(1, X0]`) into the global positivity inequality
`0 ≤ (-1) * (x * R x) * x^(-β) + C` for all `x > 1`, matching
`RHConnections.PositiveSummatory.signed_power_mellin_extension` in `Verified.lean`. -/
theorem one_sided_tail_to_global_positivity {R : ℝ → ℝ} {β X0 M : ℝ}
    (_hX0 : 1 ≤ X0) (_hβ0 : 0 ≤ β) (_hβ1 : β ≤ 1)
    (hM : 0 ≤ M)
    (hhead : ∀ x ∈ Set.Ioc (1 : ℝ) X0, R x ≤ M)
    (htail : ∀ x : ℝ, X0 ≤ x → R x ≤ x ^ (β - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x > (1 : ℝ), 0 ≤ (-1 : ℝ) * (x * R x) * x ^ (-β) + C := by
  let C : ℝ := max 1 (M * X0 ^ (1 - β))
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  by_cases hxt : X0 ≤ x
  · have hRx : R x ≤ x ^ (β - 1) := htail x hxt
    have hx_pow : x * x ^ (β - 1) * x ^ (-β) = 1 := by
      have h1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      calc
        x * x ^ (β - 1) * x ^ (-β)
            = x ^ (1 : ℝ) * x ^ (β - 1) * x ^ (-β) := by nth_rw 1 [h1]
        _ = x ^ (1 + (β - 1)) * x ^ (-β) := by rw [← Real.rpow_add hx0]
        _ = x ^ β * x ^ (-β) := by ring_nf
        _ = x ^ (β + -β) := by rw [← Real.rpow_add hx0]
        _ = x ^ (0 : ℝ) := by ring_nf
        _ = 1 := Real.rpow_zero x
    have hprod_le : (x * R x) * x ^ (-β) ≤ 1 := by
      have hxp : 0 ≤ x * x ^ (-β) := by positivity
      calc
        (x * R x) * x ^ (-β) = R x * (x * x ^ (-β)) := by ring
        _ ≤ x ^ (β - 1) * (x * x ^ (-β)) := mul_le_mul_of_nonneg_right hRx hxp
        _ = x * x ^ (β - 1) * x ^ (-β) := by ring
        _ = 1 := hx_pow
    have h1C : (1 : ℝ) ≤ C := le_max_left _ _
    linarith
  · have hx_lt : x ≤ X0 := (lt_of_not_ge hxt).le
    have hRx : R x ≤ M := hhead x ⟨hx, hx_lt⟩
    have hx_exp : x * x ^ (-β) = x ^ (1 - β) := by
      have h1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      calc
        x * x ^ (-β) = x ^ (1 : ℝ) * x ^ (-β) := by nth_rw 1 [h1]
        _ = x ^ (1 + -β) := by rw [← Real.rpow_add hx0]
        _ = x ^ (1 - β) := by ring_nf
    have hxp : 0 ≤ x * x ^ (-β) := by positivity
    have hx_mono : x ^ (1 - β) ≤ X0 ^ (1 - β) :=
      Real.rpow_le_rpow hx0.le hx_lt (by linarith)
    have hprod_le : (x * R x) * x ^ (-β) ≤ C := by
      calc
        (x * R x) * x ^ (-β) = R x * (x * x ^ (-β)) := by ring
        _ ≤ M * (x * x ^ (-β)) := mul_le_mul_of_nonneg_right hRx hxp
        _ = M * x ^ (1 - β) := by rw [hx_exp]
        _ ≤ M * X0 ^ (1 - β) := mul_le_mul_of_nonneg_left hx_mono hM
        _ ≤ C := le_max_right _ _
    linarith

/-- Analytic continuation half of Liu Lemma 46.1 (`pp. 546–547`), proved by
directly invoking `RHConnections.PositiveSummatory.signed_power_mellin_extension`
from `Verified.lean` on `E x = x * R x`. -/
theorem liu_lemma_46_1_analytic_continuation {R : ℝ → ℝ} {G : ℂ → ℂ} {β C : ℝ}
    (hm : Measurable R)
    (hG : ∀ b : ℝ, 0 < b → AnalyticAt ℂ G (b : ℂ))
    (hMellin : ∀ s : ℂ, 1 < s.re →
      IntegrableOn (fun x : ℝ => (R x : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi 1) ∧
      (∫ x in Set.Ioi (1 : ℝ), (R x : ℂ) * (x : ℂ) ^ (-s)) = G s / s)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hC : ∀ x > (1 : ℝ), 0 ≤ (-1 : ℝ) * (x * R x) * x ^ (-β) + C) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A {s : ℂ | β < s.re} ∧
      ∀ s : ℂ, 1 < s.re → A s = G s := by
  let E : ℝ → ℝ := fun x => x * R x
  have hmE : Measurable E := measurable_id.mul hm
  have hEuler : ∀ s : ℂ, 1 < s.re →
      IntegrableOn (fun x : ℝ => (E x : ℂ) * (x : ℂ) ^ (-(s + 1))) (Set.Ioi 1) ∧
      (∫ x in Set.Ioi (1 : ℝ), (E x : ℂ) * (x : ℂ) ^ (-(s + 1))) = G s / s := by
    intro s hs
    obtain ⟨hint, heq⟩ := hMellin s hs
    have hcongr : Set.EqOn
        (fun x : ℝ => (E x : ℂ) * (x : ℂ) ^ (-(s + 1)))
        (fun x : ℝ => (R x : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi 1) := by
      intro x hx
      have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hx
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have hxpow : (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
        calc
          (x : ℂ) * (x : ℂ) ^ (-(s + 1))
              = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
          _ = (x : ℂ) ^ ((1 : ℂ) + -(s + 1)) := by rw [← Complex.cpow_add _ _ hxc]
          _ = (x : ℂ) ^ (-s) := by congr 1; ring
      dsimp [E]
      rw [Complex.ofReal_mul, mul_right_comm, hxpow, mul_comm]
    refine ⟨hint.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, heq]
  exact RHConnections.PositiveSummatory.signed_power_mellin_extension
    hmE hG hEuler hβ0 hβ1 (Or.inr rfl) hC

/-- Conditional top-level bridge (Liu Theorem 1.1 & Section 47, p. 550):
given Liu's Part VI prime-remainder analytic exclusion rule at arbitrary
half-plane strips `β > 1/2`, `RiemannHypothesis` follows via
`RHConnections.PoleCompensation.riemannHypothesis_of_right_zero_free`.
Pairs structurally with `RHConnections.RieszPrimeMellin.RH_of_one_sided_riesz_bounds`. -/
def LiuPartVINonvanishingRule (R_prime : ℕ → ℝ → ℝ) : Prop :=
  ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ x > (1 : ℝ), 0 ≤ (-1 : ℝ) * (x * R_prime d x) * x ^ (-β) + C) ∧
      (∀ s : ℂ, β < s.re → |s.im| ≤ H0 →
        (∀ x > (1 : ℝ), 0 ≤ (-1 : ℝ) * (x * R_prime d x) * x ^ (-β) + C) →
        riemannZeta s ≠ 0)

/-- Conditional conclusion of Liu's Part VI into Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_liu_part_vi {R_prime : ℕ → ℝ → ℝ}
    (hPartVI : LiuPartVINonvanishingRule R_prime) :
    RiemannHypothesis := by
  refine RHConnections.PoleCompensation.riemannHypothesis_of_right_zero_free ?_
  intro s hs
  let β : ℝ := (1 / 2 + min s.re 1) / 2
  have hβ_gt : 1 / 2 < β := by
    have : 1 / 2 < min s.re 1 := lt_min hs (by norm_num)
    dsimp [β]
    linarith
  have hβ_lt : β < 1 := by
    have : min s.re 1 ≤ 1 := min_le_right _ _
    dsimp [β]
    linarith
  have hs_gt : β < s.re := by
    have : min s.re 1 ≤ s.re := min_le_left _ _
    dsimp [β]
    linarith
  let H0 : ℝ := |s.im| + 1
  have hH0 : 0 < H0 := by positivity
  obtain ⟨d, C, _, hC, hfree⟩ := hPartVI β H0 hβ_gt hβ_lt hH0
  exact hfree s hs_gt (by linarith) hC

/-- Direct statement link between `Verified.lean`'s untwisted one-sided Riesz
criterion (`RieszSignedCriterion.lean`, line 49) and Liu's one-sided Part VI
nonvanishing mechanism. -/
theorem one_sided_riesz_implies_liu_conclusion
    (hRiesz : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x > (1 : ℝ),
      0 ≤ (-1 : ℝ) * RHConnections.RieszPrimeMellin.rieszError x * x ^ (-(1 / 2 + ε)) + C) :
    RiemannHypothesis :=
  RHConnections.RieszPrimeMellin.RH_of_one_sided_riesz_bounds (Or.inr rfl) hRiesz

end BaiyingLiu.OneSidedMellinBridge
