import Verified
import CyclotomicFibreReduction
import CovolumeCancellation
import OneSidedMellinBridge

/-!
# Liu–Sernau Proof Spine Assembly and Typed Hole Interfaces

Separate, streamlined Lean 4.35.0 assembly workspace isolating the Baiying Liu
(`arXiv:2611.38136v1`, 27 Nov 2026) / Sernau `[65]` / Alpöge `[3]` 6-part spine
from unused Alpöge-v1 branches (Wilson/Dieudonné cohomology, Harder–Narasimhan
slopes, character-box/zero-density `ch_core`/`mollM_norm_le`, and Siegel–Klingen
forms, which remain preserved in the Proof Atlas).

Every unformalized theorem from Parts II–V and Part VI of Liu (`arXiv:2611.38136v1`)
is represented here as an explicit typed Lean `structure` without `sorry` or
custom axioms. Supplying concrete inhabitants of these structures compiles
immediately through the kernel-verified `CovolumeCancellation` and
`OneSidedMellinBridge` lemmas to Mathlib's `RiemannHypothesis`.

Attribution:
- Mathematical source: Baiying Liu (`arXiv:2611.38136v1`), Sernau `[65]`, Alpöge `[3]`.
- Reuses verified core modules from `Verified.lean` and `BAI_YING_LIU_2611_38136_LEAN_20261201`.
- Assembly workspace prepared for `saphir` (Vision seat).
-/

noncomputable section

namespace RHAssembly.LiuSpine

open BaiyingLiu.CyclotomicFibre
open BaiyingLiu.CovolumeCancellation
open BaiyingLiu.OneSidedMellinBridge

/-- Typed interface for the integer-cutoff (`x = ⌊y⌋`) automorphic, covolume,
and product-formula determinant inputs from Parts II–V of Baiying Liu
(`arXiv:2611.38136v1`), together with the auxiliary prime-remainder bounds at
`x1` from Proposition 47.1 (`p. 550`). -/
structure PartII_to_V_IntegerScaleInput
    (R_prime : ℕ → ℝ → ℝ) (d : ℕ) (x ε φ : ℝ) : Type where
  c : ℝ
  delta : ℝ
  s : ℝ
  b_short : ℝ
  j_gamma : ℝ
  j_Z : ℝ
  D : ℝ
  b : ℝ
  L : ℝ
  A : ℝ
  n : ℝ
  m : ℝ
  R : ℝ
  I0 : ℝ
  f : ℝ
  a : ℝ
  B : ℝ
  u : ℝ
  v : ℝ
  R_q0_x1 : ℝ
  R_1_x1 : ℝ
  hD_pos : 0 < D
  hprod : 0 ≤ c + 2 * delta + s * (b_short + j_gamma) + j_Z
  hjZ : j_Z ≤ D * (b + L - A)
  hsb : s * (b_short + j_gamma) ≤ D * b
  hbL : b ≤ L
  hcov : c ≤ n * (A - m * R + L)
  hind : delta ≤ D * I0
  hnD : n ≤ D
  hAL : 0 ≤ A + L
  hn_half : D / 2 ≤ n
  hI0_nonneg : 0 ≤ I0
  hI0 : I0 ≤ 30 * L
  hL_nonneg : 0 ≤ L
  hL_def : L = f * a * B ^ 4
  hB_ge : 128 ≤ B
  hfa : 0 ≤ f * a
  hR_eq : R = a * v * (R_prime d x - R_q0_x1) + a * u * R_1_x1
  ha : 0 < a
  hv : 0 < v
  hm : 0 < m
  hu_nonneg : 0 ≤ u
  hphi : 0 ≤ φ
  huv : u / v ≤ B
  hf : f = φ * u
  hx : 1 ≤ x
  hε_pos : 0 < ε
  hε_top : ε < 1 / 100
  hB_le : B ≤ 2 * x ^ ε
  hm_le : Real.sqrt x ≤ m
  h_aux1 : |R_q0_x1| ≤ x ^ (-2 : ℝ)
  h_aux2 : |R_1_x1| ≤ x ^ (-2 : ℝ)

/-- Chains the five kernel-verified `CovolumeCancellation` lemmas (`Prop 23.1`,
scale cancellation, `Prop 5.3`, covolume isolation, and `Prop 47.1`) to obtain
Liu's explicit integer-cutoff one-sided remainder bound from Parts II–V. -/
theorem integer_remainder_of_parts_II_to_V {R_prime : ℕ → ℝ → ℝ} {d : ℕ} {x ε φ : ℝ}
    (h : PartII_to_V_IntegerScaleInput R_prime d x ε φ) :
    R_prime d x ≤ (64 * φ + 3) * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
  have hlower : h.D * (h.A - 3 * h.L) ≤ h.c + 2 * h.delta :=
    product_formula_lower_bound h.hD_pos.le h.hprod h.hjZ h.hsb h.hbL
  have hscaled : h.n * h.m * h.R ≤ h.D * (4 * h.L + 2 * h.I0) :=
    scale_cancellation hlower h.hcov h.hind h.hnD h.hAL
  have hprop53 : h.m * h.R ≤ h.f * h.a * h.B ^ 5 :=
    (proposition_5_3_bound h.hD_pos h.hn_half hscaled h.hI0_nonneg h.hI0
      h.hL_nonneg h.hL_def h.hB_ge h.hfa).2
  have hrem : R_prime d x ≤ φ * h.B ^ 6 / h.m + |h.R_q0_x1| + h.B * |h.R_1_x1| :=
    remainder_bound_from_covolume h.hR_eq h.ha h.hv h.hm h.hu_nonneg h.hphi
      h.huv h.hf hprop53
  have hB_nonneg : 0 ≤ h.B := le_trans (by norm_num) h.hB_ge
  exact proposition_47_1_integer_explicit h.hx h.hε_pos h.hε_top h.hphi hB_nonneg
    h.hB_le h.hm_le h.h_aux1 h.h_aux2 hrem

/-- Absorbs a constant factor `K` into an improved exponent `t2 > t1` above an
explicit threshold `X0 ≥ 1` once `K ≤ X0 ^ (t2 - t1)`. -/
theorem absorb_const_into_rpow {K t1 t2 X0 y : ℝ}
    (ht : t1 < t2) (hX0 : 1 ≤ X0) (hy : X0 ≤ y)
    (hdom : K ≤ X0 ^ (t2 - t1)) :
    K * y ^ t1 ≤ y ^ t2 := by
  have hy_pos : 0 < y := by linarith
  have hX0_pos : 0 < X0 := by linarith
  have hpow_mono : X0 ^ (t2 - t1) ≤ y ^ (t2 - t1) :=
    Real.rpow_le_rpow hX0_pos.le hy (sub_nonneg.mpr ht.le)
  have hy_t1_nonneg : 0 ≤ y ^ t1 := Real.rpow_nonneg hy_pos.le t1
  calc
    K * y ^ t1 ≤ y ^ (t2 - t1) * y ^ t1 :=
        mul_le_mul_of_nonneg_right (hdom.trans hpow_mono) hy_t1_nonneg
    _ = y ^ ((t2 - t1) + t1) := (Real.rpow_add hy_pos (t2 - t1) t1).symm
    _ = y ^ t2 := by ring_nf

/-- Typed interface closing Part VI (and feeding Parts II–V at each strip height
`β > 1/2`, height bound `H0 > 0`) in Baiying Liu (`arXiv:2611.38136v1`, §§46–47):
1. Integer-cutoff Parts II–V witnesses `∀ y ≥ X0` for `R_prime d`;
2. Integer-to-real cutoff variation step `C_step / y` and compact head bound `M`;
3. Liu Lemma 46.1 + Proposition 46.2 twist/zero-free box exclusion on `{β < Re s, |Im s| ≤ H0}`. -/
structure PartVI_CutoffAndBoxClosure (R_prime : ℕ → ℝ → ℝ) : Prop where
  strip_witness :
    ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
      ∃ d : ℕ, ∃ ε φ X0 M C_step : ℝ,
        0 < ε ∧ ε < 1 / 100 ∧ -(1 / 2 : ℝ) + 6 * ε < β - 1 ∧
        0 ≤ φ ∧ 2 ≤ X0 ∧ 0 ≤ M ∧ 0 ≤ C_step ∧
        2 * (64 * φ + 3) + C_step ≤ X0 ^ ((β - 1) - (-(1 / 2 : ℝ) + 6 * ε)) ∧
        (∀ y : ℝ, X0 ≤ y → Nonempty (PartII_to_V_IntegerScaleInput R_prime d (Nat.floor y : ℝ) ε φ)) ∧
        (∀ y : ℝ, X0 ≤ y → R_prime d y - R_prime d (Nat.floor y : ℝ) ≤ C_step / y) ∧
        (∀ y ∈ Set.Ioc (1 : ℝ) X0, R_prime d y ≤ M) ∧
        (∀ C : ℝ, 0 ≤ C →
          (∀ x > (1 : ℝ), 0 ≤ (-1 : ℝ) * (x * R_prime d x) * x ^ (-β) + C) →
          ∀ s : ℂ, β < s.re → |s.im| ≤ H0 → riemannZeta s ≠ 0)

/-- Reduces `PartVI_CutoffAndBoxClosure` to `OneSidedMellinBridge.LiuPartVINonvanishingRule`. -/
theorem part_vi_rule_of_spine {R_prime : ℕ → ℝ → ℝ}
    (h : PartVI_CutoffAndBoxClosure R_prime) :
    LiuPartVINonvanishingRule R_prime := by
  intro β H0 hβ_gt hβ_lt hH0
  obtain ⟨d, ε, φ, X0, M, C_step, hε_pos, hε_top, hexp_lt, hφ, hX0_ge2, hM,
    hC_step, hdom, h_int_witness, h_diff, h_head, h_box⟩ :=
    h.strip_witness β H0 hβ_gt hβ_lt hH0
  let t : ℝ := -(1 / 2 : ℝ) + 6 * ε
  have ht_lo : -1 < t := by dsimp [t]; linarith
  have ht_hi : t < 0 := by dsimp [t]; linarith
  have hC_int : 0 ≤ (64 * φ + 3 : ℝ) := by linarith
  have htail : ∀ y : ℝ, X0 ≤ y → R_prime d y ≤ y ^ (β - 1) := by
    intro y hy
    obtain ⟨hw⟩ := h_int_witness y hy
    have h_int : R_prime d (Nat.floor y : ℝ) ≤ (64 * φ + 3) * ((Nat.floor y : ℝ) ^ t) :=
      integer_remainder_of_parts_II_to_V hw
    have h_real : R_prime d y ≤ (2 * (64 * φ + 3) + C_step) * y ^ t :=
      real_cutoff_extension (le_trans hX0_ge2 hy) ht_lo ht_hi hC_int hC_step
        h_int (h_diff y hy)
    have h_abs : (2 * (64 * φ + 3) + C_step) * y ^ t ≤ y ^ (β - 1) :=
      absorb_const_into_rpow hexp_lt (by linarith) hy hdom
    exact h_real.trans h_abs
  have hX0_ge1 : 1 ≤ X0 := by linarith
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨C, hC_nonneg, hC_pos⟩ :=
    one_sided_tail_to_global_positivity hX0_ge1 hβ0 hβ_lt.le hM h_head htail
  refine ⟨d, C, hC_nonneg, hC_pos, ?_⟩
  intro s hs_re hs_im hC_again
  exact h_box C hC_nonneg hC_again s hs_re hs_im

/-- Master Liu–Sernau assembly theorem: patching `PartVI_CutoffAndBoxClosure`
immediately compiles through `OneSidedMellinBridge` and `Verified.olean` to
Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_liu_spine {R_prime : ℕ → ℝ → ℝ}
    (h : PartVI_CutoffAndBoxClosure R_prime) :
    RiemannHypothesis :=
  riemannHypothesis_of_liu_part_vi (part_vi_rule_of_spine h)

/-- Re-export of the kernel-verified arithmetic anchor for Liu's modulus `q0 = 18480`
and residue `d0 = 9239`. -/
theorem liu_modulus_anchor :
    Nat.totient 18480 = 3840 ∧
      8 ∣ 18480 ∧
      9239 % 8 = 7 ∧
      Nat.Coprime 9239 18480 ∧
      Nat.Prime 9239 ∧
      64 * Nat.totient 18480 + 3 = 245763 :=
  liu_modulus_facts

end RHAssembly.LiuSpine
