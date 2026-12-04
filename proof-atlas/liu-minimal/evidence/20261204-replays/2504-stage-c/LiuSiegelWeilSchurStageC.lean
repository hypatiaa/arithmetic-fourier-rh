import LiuFirstArrowWordBound
import LiuLatticeReconstruction
import LiuFirstArrowGramClosure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Liu Global Adelic Siegel–Weil, Archimedean Schur Projector, & Stage C Arithmetic/Analytical Bridges

Additive module downstream of `LiuFirstArrowWordBound`, `LiuLatticeReconstruction`, and
`LiuFirstArrowGramClosure` (`arXiv:2611.38136v1` §§17.2, 34.2.2, 37, 40.2.1–40.2.4, 43.4, 47).
Zero `sorry`, zero `admit`, zero `RH`/`GRH` assumptions, compiled with `-DwarningAsError=true`
and verified independently by `leanchecker`.

1. **Global Adelic All-Schwartz Siegel–Weil & Graph Unfolding (§§34.2.2, 40.2.1):**
   - `siegel_weil_strict_range_margin`: strict Weil convergence margin `2 * n < s ⇒ n < s - w`
     when `2 * w ≤ s`, and `n / 2 < (s - n) / 2`.
   - `doubled_seminorm_rapid_decay_bound`: polynomial height growth `C H(g)^ν H(g')^ν` paired
     with rapid source decay `H^{-(ν + β)}` integrates absolutely on `μ.prod μ`.
   - `finite_graph_sum_unfolding` and `finite_doubling_theta_seesaw`: exact unfolding of the
     doubled graph sum into `(Fintype.card Γ : ℂ) * V_T * ∑ a, K a * (∑ g', conj(y' g') * y(g' * a))`.
2. **Archimedean Discrete-Series Schur-Orthogonality Projector & Real Convolution (§§34.2.2, 40.2.3–40.2.4):**
   - `schurProjector`: Bochner Haar operator `p_λ x := (d_λ : ℂ) • ∫ h, c_λ h • ω h x ∂μ`.
   - `schur_projector_self_adjoint` and `schur_projector_idempotent`: prove `p_λ* = p_λ` and `p_λ² = p_λ`.
   - `archimedean_schur_formal_degree_integral`: proves Liu's integral formula
     `∫ ⟨P, ω h P⟩ c_λ h ∂μ = d_λ⁻¹ * ‖p_λ P‖² > 0` whenever `p_λ P ≠ 0`.
   - `neumann_series_invertible_of_norm_le_half`, `finite_orbit_product_injective`, and
     `real_convolution_vanishes_of_lift_zero`: Banach Neumann inversion for `‖I - V‖ ≤ 1/2`,
     injectivity of finite orbit products, and `L y = 0 ⇒ K_∞ y = 0`.
3. **Stage C §37 & §43.4 Exact Arithmetic & Square-Transport Invariants:**
   - `liu_18480_9239_arith` & `liu_sec37_no_neg_power_one`: `9239² ≡ 1 mod 18480` and
     `∀ d ≡ 9239 (mod 18480), ∀ e ≥ 1, (d^e + 1) % 18480 ≠ 0`.
   - `liu_sec37_trinomial_legendre_bound`: exact prime-valuation carry inequality
     `v_p((u+v+w)!) ≤ v_p(u!) + v_p(v!) + v_p(w!) + 2 * log_p(u+v+w)`.
   - `liu_sec43_tp9_completion_independent`, `liu_sec43_node_covariance_cancel`, and
     `liu_sec43_square_rank_and_neg_count`.
4. **Stage C §47 Proposition 47.1 Exact Integer-to-Real Remainder Passage:**
   - `prop47_1_integer_remainder_bound`: integer cutoff bound `R_{q_0} ≤ (64 φ + 3) x^(-1/2 + 6ε)`.
   - `prop47_1_integer_to_real_passage`: continuous `y ≥ 2` passage via `⌊y⌋` and `y⁻¹ ≤ y^t`.

Prepared for `saphir` (Vision seat).
-/

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

namespace LiuSiegelWeilSchurStageC

/-! ## Section 1: Global Adelic All-Schwartz Siegel–Weil & Graph Unfolding -/

section SiegelWeilAndUnfolding

/-- Strict Weil convergence range (Liu §34.2.2 L22873, §40.2.1 L28361–28363):
if Witt index `w` of a Hermitian space of dimension `s` satisfies `2 * w ≤ s` and source rank `n`
satisfies `2 * n < s`, then `n < s - w` and `(n : ℝ) / 2 < ((s : ℝ) - n) / 2`. -/
theorem siegel_weil_strict_range_margin {s w n : ℕ} (hw : 2 * w ≤ s) (hstrict : 2 * n < s) :
    n < s - w ∧ (n : ℝ) / 2 < ((s : ℝ) - n) / 2 := by
  have h1 : n < s - w := by omega
  have h2 : (n : ℝ) / 2 < ((s : ℝ) - n) / 2 := by
    have hlt : (2 * n : ℝ) < (s : ℝ) := by exact_mod_cast hstrict
    linarith
  exact ⟨h1, h2⟩

/-- Pointwise and product-measure integrability bound for polynomial height growth
`J(g, g') ≤ C * H(g)^ν * H(g')^ν` paired with rapid-decay source functions
`‖y(g)‖ ≤ M * H(g)^(-(ν+β))` (Liu §40.2.1 L28410–28413). -/
theorem doubled_seminorm_rapid_decay_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ]
    (H : X → ℝ) (hH : ∀ x : X, 1 ≤ H x)
    (J : X × X → ℝ) (hJ_nonneg : ∀ p : X × X, 0 ≤ J p)
    (ν β C M M' : ℝ) (_hC : 0 ≤ C) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hJ_le : ∀ g g' : X, J (g, g') ≤ C * H g ^ ν * H g' ^ ν)
    (y y' : X → ℂ)
    (hy : ∀ g : X, ‖y g‖ ≤ M * H g ^ (-(ν + β)))
    (hy' : ∀ g' : X, ‖y' g'‖ ≤ M' * H g' ^ (-(ν + β)))
    (hint : Integrable (fun g : X => H g ^ (-β)) μ) :
    (∀ g g' : X, ‖y' g'‖ * ‖y g‖ * J (g, g') ≤ (C * M * M') * (H g' ^ (-β) * H g ^ (-β))) ∧
      Integrable (fun p : X × X => (C * M * M') * (H p.2 ^ (-β) * H p.1 ^ (-β))) (μ.prod μ) ∧
      (∫ p : X × X, (C * M * M') * (H p.2 ^ (-β) * H p.1 ^ (-β)) ∂(μ.prod μ)) =
        (C * M * M') * (∫ g : X, H g ^ (-β) ∂μ) ^ 2 := by
  have hpt : ∀ g g' : X, ‖y' g'‖ * ‖y g‖ * J (g, g') ≤
      (C * M * M') * (H g' ^ (-β) * H g ^ (-β)) := by
    intro g g'
    have hg_pos : 0 < H g := lt_of_lt_of_le zero_lt_one (hH g)
    have hg'_pos : 0 < H g' := lt_of_lt_of_le zero_lt_one (hH g')
    have hpow_g : H g ^ (-(ν + β)) * H g ^ ν = H g ^ (-β) := by
      rw [← Real.rpow_add hg_pos]
      congr 1
      ring
    have hpow_g' : H g' ^ (-(ν + β)) * H g' ^ ν = H g' ^ (-β) := by
      rw [← Real.rpow_add hg'_pos]
      congr 1
      ring
    have hpow_nonneg_g : 0 ≤ H g ^ (-(ν + β)) := Real.rpow_nonneg hg_pos.le _
    have hpow_nonneg_g' : 0 ≤ H g' ^ (-(ν + β)) := Real.rpow_nonneg hg'_pos.le _
    have hmul_y : ‖y' g'‖ * ‖y g‖ ≤ (M' * H g' ^ (-(ν + β))) * (M * H g ^ (-(ν + β))) :=
      mul_le_mul (hy' g') (hy g) (norm_nonneg (y g)) (mul_nonneg hM' hpow_nonneg_g')
    have hmul_J : ‖y' g'‖ * ‖y g‖ * J (g, g') ≤
        ((M' * H g' ^ (-(ν + β))) * (M * H g ^ (-(ν + β)))) * (C * H g ^ ν * H g' ^ ν) :=
      mul_le_mul hmul_y (hJ_le g g') (hJ_nonneg (g, g'))
        (mul_nonneg (mul_nonneg hM' hpow_nonneg_g') (mul_nonneg hM hpow_nonneg_g))
    calc ‖y' g'‖ * ‖y g‖ * J (g, g')
        ≤ ((M' * H g' ^ (-(ν + β))) * (M * H g ^ (-(ν + β)))) * (C * H g ^ ν * H g' ^ ν) := hmul_J
      _ = (C * M * M') * ((H g' ^ (-(ν + β)) * H g' ^ ν) * (H g ^ (-(ν + β)) * H g ^ ν)) := by ring
      _ = (C * M * M') * (H g' ^ (-β) * H g ^ (-β)) := by rw [hpow_g', hpow_g]
  have hprod_int : Integrable (fun p : X × X => H p.2 ^ (-β) * H p.1 ^ (-β)) (μ.prod μ) :=
    (hint.mul_prod hint).congr (ae_of_all _ fun p => mul_comm _ _)
  have hscaled_int : Integrable
      (fun p : X × X => (C * M * M') * (H p.2 ^ (-β) * H p.1 ^ (-β))) (μ.prod μ) :=
    hprod_int.const_mul (C * M * M')
  have hint_eq : (∫ p : X × X, (C * M * M') * (H p.2 ^ (-β) * H p.1 ^ (-β)) ∂(μ.prod μ)) =
      (C * M * M') * (∫ g : X, H g ^ (-β) ∂μ) ^ 2 := by
    rw [integral_const_mul]
    congr 1
    have hswap : (fun p : X × X => H p.2 ^ (-β) * H p.1 ^ (-β)) =
        fun p : X × X => H p.1 ^ (-β) * H p.2 ^ (-β) := funext fun p => mul_comm _ _
    rw [hswap, integral_prod_mul (μ := μ) (ν := μ) (fun g => H g ^ (-β)) (fun g' => H g' ^ (-β)),
      sq]
  exact ⟨hpt, hscaled_int, hint_eq⟩

/-- Discrete Siegel–Weil graph-sum unfolding (Liu §40.2.1 L28414–28420):
for left-`Γ`-invariant `y, y' : G → ℂ`, summing `conj(y' g') * y g * V_T * ∑ γ ∈ Γ, K(g'⁻¹ * γ * g)`
over `G × G` unfolds to `(card Γ : ℂ) * V_T * ∑ a, K a * (∑ g', conj(y' g') * y(g' * a))`. -/
theorem finite_graph_sum_unfolding {G : Type*} [Group G] [Fintype G]
    (Γ : Subgroup G) [Fintype Γ]
    (y y' : G → ℂ)
    (hy_inv : ∀ (γ : Γ) (g : G), y (γ.1 * g) = y g)
    (hy'_inv : ∀ (γ : Γ) (g : G), y' (γ.1 * g) = y' g)
    (K : G → ℂ) (V_T : ℂ) :
    (∑ g' : G, ∑ g : G,
      starRingEnd ℂ (y' g') * y g * (V_T * ∑ γ : Γ, K (g'⁻¹ * γ.1 * g))) =
    (Fintype.card Γ : ℂ) * V_T *
      ∑ a : G, K a * (∑ g' : G, starRingEnd ℂ (y' g') * y (g' * a)) := by
  have h_reidx : ∀ (γ : Γ) (g' : G),
      (∑ g : G, starRingEnd ℂ (y' g') * y g * K (g'⁻¹ * γ.1 * g)) =
      ∑ a : G, K a * (starRingEnd ℂ (y' (γ.1 * g')) * y ((γ.1 * g') * a)) := by
    intro γ g'
    have hbij : Function.Bijective (fun a : G => γ.1⁻¹ * (g' * a)) := by
      refine ⟨fun a₁ a₂ h => ?_, fun g => ⟨g'⁻¹ * (γ.1 * g), ?_⟩⟩
      · have h1 := congrArg (fun z => g'⁻¹ * (γ.1 * z)) h
        simpa using h1
      · simp
    calc (∑ g : G, starRingEnd ℂ (y' g') * y g * K (g'⁻¹ * γ.1 * g))
        = ∑ a : G, starRingEnd ℂ (y' g') * y (γ.1⁻¹ * (g' * a)) *
            K (g'⁻¹ * γ.1 * (γ.1⁻¹ * (g' * a))) :=
          (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm
      _ = ∑ a : G, K a * (starRingEnd ℂ (y' (γ.1 * g')) * y ((γ.1 * g') * a)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hker : g'⁻¹ * γ.1 * (γ.1⁻¹ * (g' * a)) = a := by group
          have hy1 : y (γ.1⁻¹ * (g' * a)) = y (g' * a) := by
            have := (hy_inv γ⁻¹ (g' * a))
            simpa using this
          have hy2 : y ((γ.1 * g') * a) = y (g' * a) := by
            rw [mul_assoc]
            exact hy_inv γ (g' * a)
          have hy'1 : y' (γ.1 * g') = y' g' := hy'_inv γ g'
          rw [hker, hy1, hy2, hy'1]
          ring
  calc (∑ g' : G, ∑ g : G,
        starRingEnd ℂ (y' g') * y g * (V_T * ∑ γ : Γ, K (g'⁻¹ * γ.1 * g)))
      = ∑ γ : Γ, ∑ g' : G, ∑ g : G,
          V_T * (starRingEnd ℂ (y' g') * y g * K (g'⁻¹ * γ.1 * g)) := by
        calc (∑ g' : G, ∑ g : G,
              starRingEnd ℂ (y' g') * y g * (V_T * ∑ γ : Γ, K (g'⁻¹ * γ.1 * g)))
            = ∑ g' : G, ∑ g : G, ∑ γ : Γ,
                V_T * (starRingEnd ℂ (y' g') * y g * K (g'⁻¹ * γ.1 * g)) := by
              refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ => by ring
          _ = ∑ g' : G, ∑ γ : Γ, ∑ g : G,
                V_T * (starRingEnd ℂ (y' g') * y g * K (g'⁻¹ * γ.1 * g)) := by
              refine Finset.sum_congr rfl fun g' _ => ?_
              exact Finset.sum_comm
          _ = ∑ γ : Γ, ∑ g' : G, ∑ g : G,
                V_T * (starRingEnd ℂ (y' g') * y g * K (g'⁻¹ * γ.1 * g)) := Finset.sum_comm
    _ = V_T * ∑ γ : Γ, ∑ g' : G,
          ∑ g : G, starRingEnd ℂ (y' g') * y g * K (g'⁻¹ * γ.1 * g) := by
        simp_rw [← Finset.mul_sum]
    _ = V_T * ∑ γ : Γ, ∑ g' : G,
          ∑ a : G, K a * (starRingEnd ℂ (y' (γ.1 * g')) * y ((γ.1 * g') * a)) := by
        refine congrArg (V_T * ·) (Finset.sum_congr rfl fun γ _ =>
          Finset.sum_congr rfl fun g' _ => h_reidx γ g')
    _ = V_T * ∑ γ : Γ, ∑ a : G,
          K a * (∑ g' : G, starRingEnd ℂ (y' g') * y (g' * a)) := by
        refine congrArg (V_T * ·) (Finset.sum_congr rfl fun γ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
        refine congrArg (K a * ·) ?_
        exact Fintype.sum_bijective (fun g' : G => γ.1 * g')
          ⟨fun x y h => mul_left_cancel h, fun y => ⟨γ.1⁻¹ * y, by simp⟩⟩ _ _ (fun _ => rfl)
    _ = (Fintype.card Γ : ℂ) * V_T *
          ∑ a : G, K a * (∑ g' : G, starRingEnd ℂ (y' g') * y (g' * a)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Finite Siegel–Weil doubling theta seesaw (`L f y h := ∑ g, y g * θ f g h`):
combining target Siegel–Weil identity on `θ` with `finite_graph_sum_unfolding`. -/
theorem finite_doubling_theta_seesaw {G H : Type*} [Group G] [Fintype G] [Fintype H]
    (Γ : Subgroup G) [Fintype Γ]
    (y y' : G → ℂ)
    (hy_inv : ∀ (γ : Γ) (g : G), y (γ.1 * g) = y g)
    (hy'_inv : ∀ (γ : Γ) (g : G), y' (γ.1 * g) = y' g)
    (θf θf' : G → H → ℂ) (K : G → ℂ) (V_T : ℂ)
    (hSW : ∀ g' g : G,
      (∑ h : H, starRingEnd ℂ (θf' g' h) * θf g h) = V_T * ∑ γ : Γ, K (g'⁻¹ * γ.1 * g)) :
    (∑ h : H, starRingEnd ℂ (∑ g' : G, y' g' * θf' g' h) * (∑ g : G, y g * θf g h)) =
      (Fintype.card Γ : ℂ) * V_T *
        ∑ a : G, K a * (∑ g' : G, starRingEnd ℂ (y' g') * y (g' * a)) := by
  calc (∑ h : H, starRingEnd ℂ (∑ g' : G, y' g' * θf' g' h) * (∑ g : G, y g * θf g h))
      = ∑ h : H, ∑ g' : G, ∑ g : G,
          starRingEnd ℂ (y' g') * y g * (starRingEnd ℂ (θf' g' h) * θf g h) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_mul]
        ring
    _ = ∑ g' : G, ∑ g : G,
          starRingEnd ℂ (y' g') * y g * (∑ h : H, starRingEnd ℂ (θf' g' h) * θf g h) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ g' : G, ∑ g : G,
          starRingEnd ℂ (y' g') * y g * (V_T * ∑ γ : Γ, K (g'⁻¹ * γ.1 * g)) := by
        refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun g _ => ?_
        rw [hSW g' g]
    _ = (Fintype.card Γ : ℂ) * V_T *
          ∑ a : G, K a * (∑ g' : G, starRingEnd ℂ (y' g') * y (g' * a)) :=
        finite_graph_sum_unfolding Γ y y' hy_inv hy'_inv K V_T

end SiegelWeilAndUnfolding

/-! ## Section 2: Archimedean Schur-Orthogonality Integral Projector & Real Convolution -/

section ArchimedeanSchurAndNeumann

/-- Explicit Archimedean discrete-series Schur projector operator
`p_λ x := (d_λ : ℂ) • ∫ h, c_λ h • ω h x ∂μ` (Liu §34.2.2 L22947–22952). -/
noncomputable def schurProjector {G E : Type*} [MeasurableSpace G] (μ : Measure G)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ω : G → E →L[ℂ] E) (c_lam : G → ℂ) (d_lam : ℝ) (x : E) : E :=
  (d_lam : ℂ) • ∫ h : G, c_lam h • ω h x ∂μ

/-- `p_λ* = p_λ`: Bochner Haar self-adjointness of `schurProjector` under `IsInvInvariant μ`,
unitarity of `ω`, and `c_λ(h⁻¹) = conj(c_λ(h))`. -/
theorem schur_projector_self_adjoint {G E : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) [Measure.IsInvInvariant μ] [MeasurableInv G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ω : G → E →L[ℂ] E)
    (hω_unit : ∀ (h : G) (x y : E), ⟪ω h x, y⟫_ℂ = ⟪x, ω h⁻¹ y⟫_ℂ)
    (c_lam : G → ℂ) (hc_symm : ∀ h : G, c_lam h⁻¹ = starRingEnd ℂ (c_lam h))
    (d_lam : ℝ)
    (x y : E)
    (hintx : Integrable (fun h : G => c_lam h • ω h x) μ)
    (hinty : Integrable (fun h : G => c_lam h • ω h y) μ) :
    ⟪schurProjector μ ω c_lam d_lam x, y⟫_ℂ = ⟪x, schurProjector μ ω c_lam d_lam y⟫_ℂ := by
  let L_y : E →SL[starRingEnd ℂ] ℂ :=
    { toFun := fun z => ⟪z, y⟫_ℂ
      map_add' := fun a b => inner_add_left a b y
      map_smul' := fun c a => inner_smul_left a y c
      cont := continuous_inner.comp (continuous_id.prodMk continuous_const) }
  let R_x : E →L[ℂ] ℂ := innerSL ℂ x
  have h1 : ⟪schurProjector μ ω c_lam d_lam x, y⟫_ℂ =
      (d_lam : ℂ) * ∫ h : G, starRingEnd ℂ (c_lam h) * ⟪ω h x, y⟫_ℂ ∂μ := by
    unfold schurProjector
    rw [inner_smul_left]
    have hconj : starRingEnd ℂ (d_lam : ℂ) = (d_lam : ℂ) := Complex.conj_ofReal d_lam
    rw [hconj]
    have hcomm := ContinuousLinearMap.integral_comp_commSL (σ := starRingEnd ℂ)
      (hσ := fun r z => by simp) L_y hintx
    change (d_lam : ℂ) * L_y (∫ h : G, c_lam h • ω h x ∂μ) = _
    rw [← hcomm]
    congr 1
    refine integral_congr_ae (ae_of_all μ fun h => ?_)
    change ⟪c_lam h • ω h x, y⟫_ℂ = starRingEnd ℂ (c_lam h) * ⟪ω h x, y⟫_ℂ
    exact inner_smul_left (ω h x) y (c_lam h)
  have h2 : ⟪x, schurProjector μ ω c_lam d_lam y⟫_ℂ =
      (d_lam : ℂ) * ∫ h : G, c_lam h * ⟪x, ω h y⟫_ℂ ∂μ := by
    unfold schurProjector
    rw [inner_smul_right]
    have hcomm := ContinuousLinearMap.integral_comp_comm R_x hinty
    change (d_lam : ℂ) * R_x (∫ h : G, c_lam h • ω h y ∂μ) = _
    rw [← hcomm]
    congr 1
    refine integral_congr_ae (ae_of_all μ fun h => ?_)
    change ⟪x, c_lam h • ω h y⟫_ℂ = c_lam h * ⟪x, ω h y⟫_ℂ
    exact inner_smul_right x (ω h y) (c_lam h)
  rw [h1, h2]
  congr 1
  calc (∫ h : G, starRingEnd ℂ (c_lam h) * ⟪ω h x, y⟫_ℂ ∂μ)
      = ∫ h : G, c_lam h⁻¹ * ⟪x, ω h⁻¹ y⟫_ℂ ∂μ := by
        refine integral_congr_ae (ae_of_all μ fun h => ?_)
        dsimp only
        rw [← hc_symm h, hω_unit h x y]
    _ = ∫ h : G, c_lam h * ⟪x, ω h y⟫_ℂ ∂μ :=
        integral_inv_eq_self (fun h : G => c_lam h * ⟪x, ω h y⟫_ℂ) μ

/-- `p_λ² = p_λ`: Bochner Fubini idempotence of `schurProjector` from Schur orthogonality
`∫ c_λ(g * h⁻¹) * c_λ(h) ∂μ = d_λ⁻¹ * c_λ(g)`. -/
theorem schur_projector_idempotent {G E : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [Measure.IsInvInvariant μ] [SFinite μ]
    [MeasurableMul G] [MeasurableInv G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ω : G → E →L[ℂ] E)
    (hω_mul : ∀ (g h : G) (x : E), ω g (ω h x) = ω (g * h) x)
    (c_lam : G → ℂ) (d_lam : ℝ) (hd : 0 < d_lam)
    (hschur : ∀ g : G, ∫ h : G, c_lam (g * h⁻¹) * c_lam h ∂μ = ((d_lam⁻¹ : ℝ) : ℂ) * c_lam g)
    (x : E)
    (hint_in : Integrable (fun h : G => c_lam h • ω h x) μ)
    (_hint_left : ∀ g : G, Integrable (fun h : G => c_lam g • (c_lam h • ω (g * h) x)) μ)
    (hint_prod : Integrable (Function.uncurry fun (g h : G) => c_lam g • (c_lam h • ω (g * h) x)) (μ.prod μ))
    (hint_swap : Integrable
      (Function.uncurry fun (k h : G) => c_lam (k * h⁻¹) • (c_lam h • ω k x)) (μ.prod μ)) :
    schurProjector μ ω c_lam d_lam (schurProjector μ ω c_lam d_lam x) =
      schurProjector μ ω c_lam d_lam x := by
  have h_reidx : (∫ g : G, ∫ h : G, c_lam g • (c_lam h • ω (g * h) x) ∂μ ∂μ) =
      ∫ h : G, ∫ k : G, c_lam (k * h⁻¹) • (c_lam h • ω k x) ∂μ ∂μ := by
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (ae_of_all μ fun h => ?_)
    have h_right : ∀ φ : G → E, (∫ g : G, φ (g * h) ∂μ) = ∫ k : G, φ k ∂μ := by
      intro φ
      calc (∫ g : G, φ (g * h) ∂μ)
          = ∫ g : G, φ (g⁻¹ * h) ∂μ := (integral_inv_eq_self (fun g => φ (g * h)) μ).symm
        _ = ∫ g : G, φ (h⁻¹ * g)⁻¹ ∂μ := by
            refine integral_congr_ae (ae_of_all μ fun g => ?_)
            dsimp only
            rw [mul_inv_rev, inv_inv]
        _ = ∫ g : G, φ g⁻¹ ∂μ := integral_mul_left_eq_self (fun z => φ z⁻¹) h⁻¹
        _ = ∫ k : G, φ k ∂μ := integral_inv_eq_self φ μ
    have hshift := h_right (fun k => c_lam (k * h⁻¹) • (c_lam h • ω k x))
    simp only [mul_inv_cancel_right] at hshift
    exact hshift
  calc schurProjector μ ω c_lam d_lam (schurProjector μ ω c_lam d_lam x)
      = (d_lam : ℂ) • ∫ g : G, c_lam g • ((d_lam : ℂ) • ∫ h : G, c_lam h • ω (g * h) x ∂μ) ∂μ := by
        unfold schurProjector
        congr 1
        refine integral_congr_ae (ae_of_all μ fun g => ?_)
        dsimp only
        rw [map_smul, (ContinuousLinearMap.integral_comp_comm (ω g) hint_in).symm]
        refine congrArg (c_lam g • ·)
          (congrArg ((d_lam : ℂ) • ·) (integral_congr_ae (ae_of_all μ fun h => ?_)))
        dsimp only
        rw [map_smul, hω_mul g h x]
    _ = ((d_lam : ℂ) * (d_lam : ℂ)) •
          ∫ g : G, c_lam g • ∫ h : G, c_lam h • ω (g * h) x ∂μ ∂μ := by
        have hswap_smul : (fun g : G => c_lam g • ((d_lam : ℂ) • ∫ h : G, c_lam h • ω (g * h) x ∂μ)) =
            fun g : G => (d_lam : ℂ) • (c_lam g • ∫ h : G, c_lam h • ω (g * h) x ∂μ) :=
          funext fun g => smul_comm _ _ _
        rw [hswap_smul, integral_smul, smul_smul]
    _ = ((d_lam : ℂ) * (d_lam : ℂ)) •
          ∫ g : G, ∫ h : G, c_lam g • (c_lam h • ω (g * h) x) ∂μ ∂μ := by
        congr 1
        refine integral_congr_ae (ae_of_all μ fun g => ?_)
        exact (integral_smul (c_lam g) (fun h => c_lam h • ω (g * h) x)).symm
    _ = ((d_lam : ℂ) * (d_lam : ℂ)) •
          ∫ k : G, ∫ h : G, (c_lam (k * h⁻¹) * c_lam h) • ω k x ∂μ ∂μ := by
        rw [h_reidx, ← integral_integral_swap hint_swap]
        congr 1
        refine integral_congr_ae (ae_of_all μ fun k => integral_congr_ae (ae_of_all μ fun h => ?_))
        dsimp only
        rw [smul_smul]
    _ = ((d_lam : ℂ) * (d_lam : ℂ)) •
          ∫ k : G, (((d_lam⁻¹ : ℝ) : ℂ) * c_lam k) • ω k x ∂μ := by
        congr 1
        refine integral_congr_ae (ae_of_all μ fun k => ?_)
        dsimp only
        rw [integral_smul_const, hschur k]
    _ = (d_lam : ℂ) • ∫ k : G, c_lam k • ω k x ∂μ := by
        have hpull : (fun k : G => (((d_lam⁻¹ : ℝ) : ℂ) * c_lam k) • ω k x) =
            fun k : G => ((d_lam⁻¹ : ℝ) : ℂ) • (c_lam k • ω k x) :=
          funext fun k => (smul_smul _ _ _).symm
        rw [hpull, integral_smul, smul_smul]
        congr 1
        push_cast
        field_simp [hd.ne']

/-- **Archimedean formal-degree integral formula (Liu §34.2.2 p. 383 L22949–22952):**
For `p_λ = schurProjector μ ω c_λ d_λ` (`p_λ* = p_λ = p_λ²`, `d_λ > 0`),
`∫ ⟨P, ω h P⟩ c_λ h ∂μ = d_λ⁻¹ * ‖p_λ P‖²`, strictly positive when `p_λ P ≠ 0`. -/
theorem archimedean_schur_formal_degree_integral {G E : Type*} [MeasurableSpace G]
    (μ : Measure G)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ω : G → E →L[ℂ] E) (c_lam : G → ℂ) (d_lam : ℝ) (hd : 0 < d_lam)
    (P : E)
    (hintP : Integrable (fun h : G => c_lam h • ω h P) μ)
    (hsa : ⟪schurProjector μ ω c_lam d_lam P, schurProjector μ ω c_lam d_lam P⟫_ℂ =
      ⟪P, schurProjector μ ω c_lam d_lam (schurProjector μ ω c_lam d_lam P)⟫_ℂ)
    (hidem : schurProjector μ ω c_lam d_lam (schurProjector μ ω c_lam d_lam P) =
      schurProjector μ ω c_lam d_lam P)
    (hnz : schurProjector μ ω c_lam d_lam P ≠ 0) :
    (∫ h : G, ⟪P, ω h P⟫_ℂ * c_lam h ∂μ) =
        ((d_lam⁻¹ * ‖schurProjector μ ω c_lam d_lam P‖ ^ 2 : ℝ) : ℂ) ∧
      0 < d_lam⁻¹ * ‖schurProjector μ ω c_lam d_lam P‖ ^ 2 := by
  let R_P : E →L[ℂ] ℂ := innerSL ℂ P
  have hinner_int : ⟪P, schurProjector μ ω c_lam d_lam P⟫_ℂ =
      (d_lam : ℂ) * ∫ h : G, ⟪P, ω h P⟫_ℂ * c_lam h ∂μ := by
    unfold schurProjector
    rw [inner_smul_right]
    have hcomm := ContinuousLinearMap.integral_comp_comm R_P hintP
    change (d_lam : ℂ) * R_P (∫ h : G, c_lam h • ω h P ∂μ) = _
    rw [← hcomm]
    congr 1
    refine integral_congr_ae (ae_of_all μ fun h => ?_)
    change ⟪P, c_lam h • ω h P⟫_ℂ = ⟪P, ω h P⟫_ℂ * c_lam h
    rw [inner_smul_right, mul_comm]
  have hnorm_sq : ⟪P, schurProjector μ ω c_lam d_lam P⟫_ℂ =
      ((‖schurProjector μ ω c_lam d_lam P‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪P, schurProjector μ ω c_lam d_lam P⟫_ℂ
        = ⟪P, schurProjector μ ω c_lam d_lam (schurProjector μ ω c_lam d_lam P)⟫_ℂ := by
          rw [hidem]
      _ = ⟪schurProjector μ ω c_lam d_lam P, schurProjector μ ω c_lam d_lam P⟫_ℂ := hsa.symm
      _ = ((‖schurProjector μ ω c_lam d_lam P‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
  have hres : (∫ h : G, ⟪P, ω h P⟫_ℂ * c_lam h ∂μ) =
      ((d_lam⁻¹ * ‖schurProjector μ ω c_lam d_lam P‖ ^ 2 : ℝ) : ℂ) := by
    have hdC : (d_lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    have h_eq : (d_lam : ℂ) * ∫ h : G, ⟪P, ω h P⟫_ℂ * c_lam h ∂μ =
        ((‖schurProjector μ ω c_lam d_lam P‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hinner_int, hnorm_sq]
    calc (∫ h : G, ⟪P, ω h P⟫_ℂ * c_lam h ∂μ)
        = (d_lam : ℂ)⁻¹ * ((d_lam : ℂ) * ∫ h : G, ⟪P, ω h P⟫_ℂ * c_lam h ∂μ) := by
          field_simp [hdC]
      _ = (d_lam : ℂ)⁻¹ * ((‖schurProjector μ ω c_lam d_lam P‖ ^ 2 : ℝ) : ℂ) := by rw [h_eq]
      _ = ((d_lam⁻¹ * ‖schurProjector μ ω c_lam d_lam P‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
  have hnorm_pos : 0 < ‖schurProjector μ ω c_lam d_lam P‖ := norm_pos_iff.mpr hnz
  exact ⟨hres, by positivity⟩

/-- **Banach Neumann series invertibility (`§40.2.3` L28545–28550):**
If `‖I - V‖ ≤ 1/2` on a Banach space `E`, then `∑' k, (I - V)^k` converges absolutely and is
a two-sided inverse to `V`, hence `Function.Injective V`. -/
theorem neumann_series_invertible_of_norm_le_half {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (V : E →L[ℂ] E) (hV : ‖ContinuousLinearMap.id ℂ E - V‖ ≤ 1 / 2) :
    let T := ContinuousLinearMap.id ℂ E - V
    Summable (fun k : ℕ => T ^ k) ∧
      (∑' k : ℕ, T ^ k).comp V = ContinuousLinearMap.id ℂ E ∧
      V.comp (∑' k : ℕ, T ^ k) = ContinuousLinearMap.id ℂ E ∧
      Function.Injective V := by
  intro T
  have hT_norm : ‖T‖ ≤ 1 / 2 := hV
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hnorm_bd : ∀ k : ℕ, ‖T ^ k‖ ≤ (1 / 2 : ℝ) ^ k := fun k => by
    cases k with
    | zero =>
      simp only [pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun z => by simp)
    | succ m =>
      calc ‖T ^ (m + 1)‖ ≤ ‖T‖ ^ (m + 1) := norm_pow_le' T (Nat.succ_pos m)
        _ ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg T) hT_norm (m + 1)
  have hsumm : Summable (fun k : ℕ => T ^ k) := Summable.of_norm_bounded hgeom hnorm_bd
  have hV_eq : V = ContinuousLinearMap.id ℂ E - T := (sub_sub_cancel _ _).symm
  have hmul_comp : ∀ A B : E →L[ℂ] E, A * B = A.comp B := fun _ _ => rfl
  have hcomp_mul_T : ∀ S : E →L[ℂ] E,
      (S.comp V) = S - S.comp T := fun S => by
    rw [hV_eq]
    ext x
    simp
  have hT_comp_mul : ∀ S : E →L[ℂ] E,
      (V.comp S) = S - T.comp S := fun S => by
    rw [hV_eq]
    ext x
    simp
  have hshift_l : (∑' k : ℕ, T ^ k).comp T = ∑' k : ℕ, T ^ (k + 1) := by
    have hcont : Continuous (fun S : E →L[ℂ] E => S.comp T) :=
      ContinuousLinearMap.compL ℂ E E E |>.flip T |>.continuous
    have h_tsum := (hsumm.hasSum.map (ContinuousLinearMap.compL ℂ E E E |>.flip T) hcont).tsum_eq
    refine h_tsum.symm.trans ?_
    refine tsum_congr fun k => ?_
    change (T ^ k) * T = T ^ (k + 1)
    exact (pow_succ T k).symm
  have hshift_r : T.comp (∑' k : ℕ, T ^ k) = ∑' k : ℕ, T ^ (k + 1) := by
    have hcont : Continuous (fun S : E →L[ℂ] E => T.comp S) :=
      (ContinuousLinearMap.compL ℂ E E E T).continuous
    have h_tsum := (hsumm.hasSum.map (ContinuousLinearMap.compL ℂ E E E T) hcont).tsum_eq
    refine h_tsum.symm.trans ?_
    refine tsum_congr fun k => ?_
    change T * (T ^ k) = T ^ (k + 1)
    exact (pow_succ' T k).symm
  have h_split : ∑' k : ℕ, T ^ k = ContinuousLinearMap.id ℂ E + ∑' k : ℕ, T ^ (k + 1) := by
    have h_id := hsumm.tsum_eq_zero_add
    change ∑' k : ℕ, T ^ k = (1 : E →L[ℂ] E) + ∑' k : ℕ, T ^ (k + 1)
    simpa [pow_zero] using h_id
  have hleft : (∑' k : ℕ, T ^ k).comp V = ContinuousLinearMap.id ℂ E := by
    rw [hcomp_mul_T, hshift_l]
    nth_rw 1 [h_split]
    exact add_sub_cancel_right _ _
  have hright : V.comp (∑' k : ℕ, T ^ k) = ContinuousLinearMap.id ℂ E := by
    rw [hT_comp_mul, hshift_r]
    nth_rw 1 [h_split]
    exact add_sub_cancel_right _ _
  have hinj : Function.Injective V := by
    intro x y hxy
    have hVinv : ∀ z : E, (∑' k : ℕ, T ^ k) (V z) = z := fun z => by
      have hz := congrArg (fun (S : E →L[ℂ] E) => S z) hleft
      simpa using hz
    have hvx : x = (∑' k : ℕ, T ^ k) (V x) := (hVinv x).symm
    have hvy : (∑' k : ℕ, T ^ k) (V y) = y := hVinv y
    rw [hvx, ← hvy, hxy]
  exact ⟨hsumm, hleft, hright, hinj⟩

/-- Finite product of half-contractive factors `∏ V_i` is injective (`§40.2.3` L28551–28552). -/
theorem finite_orbit_product_injective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : List (E →L[ℂ] E))
    (hL : ∀ V ∈ L, ‖ContinuousLinearMap.id ℂ E - V‖ ≤ 1 / 2) :
    Function.Injective
      (L.foldr (ContinuousLinearMap.comp : (E →L[ℂ] E) → (E →L[ℂ] E) → (E →L[ℂ] E))
        (ContinuousLinearMap.id ℂ E) : E →L[ℂ] E) := by
  induction L with
  | nil =>
    simp only [List.foldr_nil, ContinuousLinearMap.coe_id']
    exact Function.injective_id
  | cons V vs ih =>
    simp only [List.foldr_cons, ContinuousLinearMap.coe_comp]
    have hV_inj : Function.Injective V :=
      (neumann_series_invertible_of_norm_le_half V (hL V (by simp))).2.2.2
    have hvs_inj : Function.Injective
        (vs.foldr (ContinuousLinearMap.comp : (E →L[ℂ] E) → (E →L[ℂ] E) → (E →L[ℂ] E))
          (ContinuousLinearMap.id ℂ E) : E →L[ℂ] E) :=
      ih fun W hW => hL W (by simp [hW])
    exact hV_inj.comp hvs_inj

/-- **Real convolution vanishing (`§40.2.4` L28560–28594):**
If `∀ y', ⟪L y', L y⟫ = c_const * ⟪y', V_A (K_inf y)⟫` with `c_const ≠ 0`, `V_A` injective and
`V_A 0 = 0`, then `L y = 0 → K_inf y = 0`. -/
theorem real_convolution_vanishes_of_lift_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (L : E₁ → E₂) (V_A : E₁ → E₁) (K_inf : E₁ → E₁) (c_const : ℂ) (hc : c_const ≠ 0)
    (hV : Function.Injective V_A) (hV0 : V_A 0 = 0)
    (hpair : ∀ y' y : E₁, ⟪L y', L y⟫_ℂ = c_const * ⟪y', V_A (K_inf y)⟫_ℂ)
    {y : E₁} (hLy : L y = 0) : K_inf y = 0 := by
  let z := V_A (K_inf y)
  have h0 : c_const * ⟪z, z⟫_ℂ = 0 := by
    have hp := hpair z y
    rw [hLy, inner_zero_right] at hp
    exact hp.symm
  have hinner0 : ⟪z, z⟫_ℂ = 0 := (mul_eq_zero.mp h0).resolve_left hc
  have hz0 : z = 0 := inner_self_eq_zero.mp hinner0
  exact hV (hz0.trans hV0.symm)

end ArchimedeanSchurAndNeumann

/-! ## Section 3: Stage C §§37 & 43.4 Exact Arithmetic & Square-Transport Invariants -/

section StageCSec37And43

/-- `§37` / `§46–47`: Exact arithmetic properties of the modulus `q₀ = 18480`, `d₀ = 9239`. -/
theorem liu_18480_9239_arith :
    9239 ^ 2 % 18480 = 1 ∧ Nat.Coprime 9239 18480 := by
  decide

/-- **`§37` Non-cancelling negative power obstruction (`-d^e ≢ 1 mod 18480`, L25791–25792):**
For every `d ≡ 9239 (mod 18480)` and every `e ≥ 1`, `d^e` is congruent to either `9239` (odd `e`)
or `1` (even `e`) modulo `18480`, hence `(d^e + 1) % 18480 ≠ 0`. -/
theorem liu_sec37_no_neg_power_one (d e : ℕ) (hd : d % 18480 = 9239) (he : 1 ≤ e) :
    (d ^ e + 1) % 18480 ≠ 0 := by
  have h_mod : ∀ k : ℕ, d ^ (2 * k + 1) % 18480 = 9239 ∧ d ^ (2 * k + 2) % 18480 = 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hd, ?_⟩
      calc d ^ 2 % 18480 = (d % 18480) ^ 2 % 18480 := by rw [Nat.pow_mod]
        _ = 9239 ^ 2 % 18480 := by rw [hd]
        _ = 1 := by decide
    | succ k ih =>
      have hodd : d ^ (2 * (k + 1) + 1) % 18480 = 9239 := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ, Nat.mul_mod, ih.2, hd]
      have heven : d ^ (2 * (k + 1) + 2) % 18480 = 1 := by
        rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, pow_succ, Nat.mul_mod, hodd, hd]
      exact ⟨hodd, heven⟩
  rcases Nat.even_or_odd' e with ⟨k, h_even | h_odd⟩
  · subst h_even
    have hk : 1 ≤ k := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    have hpow := (h_mod m).2
    rw [Nat.add_mod, hpow]
    decide
  · subst h_odd
    have hpow := (h_mod k).1
    rw [Nat.add_mod, hpow]
    decide

private lemma nat_div_add_three_le (u v w m : ℕ) (hm : 0 < m) :
    (u + v + w) / m ≤ u / m + v / m + w / m + 2 := by
  have hu : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
  have hv : v = m * (v / m) + v % m := (Nat.div_add_mod v m).symm
  have hw : w = m * (w / m) + w % m := (Nat.div_add_mod w m).symm
  have hru : u % m < m := Nat.mod_lt u hm
  have hrv : v % m < m := Nat.mod_lt v hm
  have hrw : w % m < m := Nat.mod_lt w hm
  have hbound : u + v + w < m * (u / m + v / m + w / m + 3) := by
    calc u + v + w
        = m * (u / m) + u % m + (m * (v / m) + v % m) + (m * (w / m) + w % m) := by
          conv_lhs => rw [hu, hv, hw]
      _ = m * (u / m + v / m + w / m) + (u % m + v % m + w % m) := by ring
      _ < m * (u / m + v / m + w / m) + 3 * m := by omega
      _ = m * (u / m + v / m + w / m + 3) := by ring
  have hlt : (u + v + w) / m < u / m + v / m + w / m + 3 :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact hbound)
  omega

/-- **`§37` Trinomial Legendre valuation carry bound (L25801–25807):**
For every prime `p` and `u v w : ℕ`,
`v_p((u+v+w)!) ≤ v_p(u!) + v_p(v!) + v_p(w!) + 2 * Nat.log p (u+v+w)`. -/
theorem liu_sec37_trinomial_legendre_bound (p : ℕ) [hp : Fact p.Prime] (u v w : ℕ) :
    padicValNat p (u + v + w).factorial ≤
      padicValNat p u.factorial + padicValNat p v.factorial + padicValNat p w.factorial +
        2 * Nat.log p (u + v + w) := by
  let N := u + v + w
  let b := Nat.log p N + 1
  have hbN : Nat.log p N < b := Nat.lt_succ_self _
  have hbu : Nat.log p u < b := lt_of_le_of_lt (Nat.log_mono_right (by omega : u ≤ N)) hbN
  have hbv : Nat.log p v < b := lt_of_le_of_lt (Nat.log_mono_right (by omega : v ≤ N)) hbN
  have hbw : Nat.log p w < b := lt_of_le_of_lt (Nat.log_mono_right (by omega : w ≤ N)) hbN
  rw [padicValNat_factorial hbN, padicValNat_factorial hbu,
      padicValNat_factorial hbv, padicValNat_factorial hbw]
  have h_term : ∀ i ∈ Finset.Ico 1 b,
      (u + v + w) / p ^ i ≤ u / p ^ i + v / p ^ i + w / p ^ i + 2 := fun i _ =>
    nat_div_add_three_le u v w (p ^ i) (pow_pos hp.out.pos i)
  calc (∑ i ∈ Finset.Ico 1 b, N / p ^ i)
      ≤ ∑ i ∈ Finset.Ico 1 b, (u / p ^ i + v / p ^ i + w / p ^ i + 2) :=
        Finset.sum_le_sum h_term
    _ = (∑ i ∈ Finset.Ico 1 b, u / p ^ i) + (∑ i ∈ Finset.Ico 1 b, v / p ^ i) +
          (∑ i ∈ Finset.Ico 1 b, w / p ^ i) + ∑ _i ∈ Finset.Ico 1 b, 2 := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ i ∈ Finset.Ico 1 b, u / p ^ i) + (∑ i ∈ Finset.Ico 1 b, v / p ^ i) +
          (∑ i ∈ Finset.Ico 1 b, w / p ^ i) + 2 * Nat.log p N := by
        simp only [Finset.sum_const, Nat.card_Ico, b, Nat.add_sub_cancel, smul_eq_mul, mul_comm]

/-- **`§43.4` `(TP9)` completion independence (L30975–30985):**
Under block upper-triangular completion change `det k₂ = det k₁ * det g` and node covariance
`PF_Yg = (χ det_g)⁻¹ * PF_Y`, `(TP9)` is independent of the choice of completion. -/
theorem liu_sec43_tp9_completion_independent {R : Type*} [CommRing R]
    (χ : R →* ℂ) (det_k1 det_k2 det_g : R) (PF_Y PF_Yg : ℂ)
    (hdet : det_k2 = det_k1 * det_g)
    (hPF : PF_Yg = (χ det_g)⁻¹ * PF_Y) (hχg : χ det_g ≠ 0) :
    χ det_k2 * PF_Yg = χ det_k1 * PF_Y := by
  rw [hdet, map_mul, hPF]
  field_simp [hχg]

/-- **`§43.4` `(TP9)` edge-character node-covariance cancellation (L31000–31006):**
Opposite edge characters `χ₁, χ₂` cancel the completion determinant factor
`χ(dh / (d₁ d₂))` (`χ = (χ₁ χ₂)⁻¹`). -/
theorem liu_sec43_node_covariance_cancel {R : Type*} [CommRing R]
    (χ₁ χ₂ : Rˣ →* ℂˣ) (d₁ d₂ dh : Rˣ) (Cw : ℂ) (hCw : Cw ≠ 0) :
    ((Cw * (χ₁ d₁ : ℂ) * (χ₂ d₂ : ℂ))⁻¹ *
        ((χ₁ (dh * d₁⁻¹ * d₂⁻¹) : ℂ) * (χ₂ (dh * d₁⁻¹ * d₂⁻¹) : ℂ))⁻¹) *
      (Cw * (χ₂ (dh * d₁⁻¹) : ℂ) * (χ₁ (dh * d₂⁻¹) : ℂ)) =
      (χ₁ dh : ℂ)⁻¹ * (χ₂ dh : ℂ)⁻¹ * (χ₂ dh : ℂ) * (χ₁ dh : ℂ) := by
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  have h1a : (χ₁ d₁ : ℂ) ≠ 0 := Units.ne_zero _
  have h1b : (χ₁ d₂ : ℂ) ≠ 0 := Units.ne_zero _
  have h1c : (χ₁ dh : ℂ) ≠ 0 := Units.ne_zero _
  have h2a : (χ₂ d₁ : ℂ) ≠ 0 := Units.ne_zero _
  have h2b : (χ₂ d₂ : ℂ) ≠ 0 := Units.ne_zero _
  have h2c : (χ₂ dh : ℂ) ≠ 0 := Units.ne_zero _
  field_simp [hCw, h1a, h1b, h1c, h2a, h2b, h2c]

/-- **`§43.4` Square-transport rank parity & negative index count (L31015–31017):**
For `nz z a b := r + z + (t + z) * a + (t - z) * b`, opposite half sums satisfy
`nz 0 a b + nz 0 b a = 2 * r + 2 * t * (a + b)`, and `∀ s ≥ 1, s / 2 + (s - 1) / 2 = s - 1`. -/
theorem liu_sec43_square_rank_and_neg_count (r t a b s : ℕ) (hs : 1 ≤ s) :
    (r + 0 + (t + 0) * a + (t - 0) * b) + (r + 0 + (t + 0) * b + (t - 0) * a) =
        2 * r + 2 * t * (a + b) ∧
      s / 2 + (s - 1) / 2 = s - 1 := by
  refine ⟨?_, ?_⟩
  · simp only [add_zero, Nat.sub_zero]
    ring
  · omega

end StageCSec37And43

/-! ## Section 4: Stage C §47 Proposition 47.1 Integer-to-Real Remainder Passage -/

section StageCProp47

/-- **Proposition 47.1 (integer cutoff bound, Liu §47 L32768–32815):**
Exact algebraic extraction of `R_q0 ≤ (64 φ + 3) * x^(-1/2 + 6ε)` from the one-sided Mellin
splitting `R = a * v * (R_q0 - R_q0_x1) + a * u * R_1_x1`, `m * R ≤ f * a * B^5`,
`B ≤ 2 * x^ε`, and `|R_q0_x1|, |R_1_x1| ≤ x^(-2)`. -/
theorem prop47_1_integer_remainder_bound {x ε φ a v m u B R R_q0 R_q0_x1 R_1_x1 f : ℝ}
    (hx : 1 ≤ x) (hε_pos : 0 < ε) (_hε_lt : ε < 1 / 100) (hφ : 0 ≤ φ)
    (ha : 0 < a) (hv : 0 < v) (hm : 0 < m) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hf : f = φ * u) (huv : u / v ≤ B) (hB_le : B ≤ 2 * x ^ ε)
    (hm_le : Real.sqrt x ≤ m) (hmain : m * R ≤ f * a * B ^ 5)
    (hR : R = a * v * (R_q0 - R_q0_x1) + a * u * R_1_x1)
    (h1 : |R_q0_x1| ≤ x ^ (-2 : ℝ)) (h2 : |R_1_x1| ≤ x ^ (-2 : ℝ)) :
    R_q0 ≤ (64 * φ + 3) * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
  have hx_pos : 0 < x := by linarith
  have hav_pos : 0 < a * v := mul_pos ha hv
  have hB6 : B ^ 6 ≤ 64 * x ^ (6 * ε) := by
    have hpow : B ^ 6 ≤ (2 * x ^ ε) ^ 6 := pow_le_pow_left₀ hB hB_le 6
    have hrpow : (x ^ ε) ^ 6 = x ^ (6 * ε) := by
      rw [← Real.rpow_natCast (x ^ ε) 6, ← Real.rpow_mul hx_pos.le]
      congr 1
      ring
    calc B ^ 6 ≤ (2 * x ^ ε) ^ 6 := hpow
      _ = 64 * (x ^ ε) ^ 6 := by ring
      _ = 64 * x ^ (6 * ε) := by rw [hrpow]
  have hR_div : R / (a * v) ≤ φ * B ^ 6 / m := by
    have h1' : f * a * B ^ 5 = (φ * (u / v) * B ^ 5) * (a * v) := by
      rw [hf]
      field_simp [hv.ne']
    have huvB : φ * (u / v) * B ^ 5 ≤ φ * B ^ 6 := by
      have hB5 : 0 ≤ B ^ 5 := pow_nonneg hB 5
      calc φ * (u / v) * B ^ 5 ≤ φ * B * B ^ 5 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv hφ) hB5
        _ = φ * B ^ 6 := by ring
    have hR_le : R ≤ (φ * B ^ 6 / m) * (a * v) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm R m]
      calc m * R ≤ f * a * B ^ 5 := hmain
        _ = (φ * (u / v) * B ^ 5) * (a * v) := h1'
        _ ≤ (φ * B ^ 6) * (a * v) := mul_le_mul_of_nonneg_right huvB hav_pos.le
        _ = φ * B ^ 6 * (a * v) := by ring
    exact (div_le_iff₀ hav_pos).mpr hR_le
  have h_split : R_q0 = R / (a * v) + R_q0_x1 - (u / v) * R_1_x1 := by
    rw [hR]
    field_simp [ha.ne', hv.ne']
    ring
  have h_term1 : φ * B ^ 6 / m ≤ 64 * φ * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hnum_nonneg : 0 ≤ φ * B ^ 6 := mul_nonneg hφ (pow_nonneg hB 6)
    have hm_div : φ * B ^ 6 / m ≤ φ * B ^ 6 / Real.sqrt x :=
      div_le_div_of_nonneg_left hnum_nonneg hsqrt_pos hm_le
    have hB_num : φ * B ^ 6 / Real.sqrt x ≤ (64 * φ * x ^ (6 * ε)) / Real.sqrt x := by
      apply div_le_div_of_nonneg_right _ hsqrt_pos.le
      calc φ * B ^ 6 ≤ φ * (64 * x ^ (6 * ε)) := mul_le_mul_of_nonneg_left hB6 hφ
        _ = 64 * φ * x ^ (6 * ε) := by ring
    have hsqrt_eq : x ^ (-(1 / 2 : ℝ) + 6 * ε) = x ^ (6 * ε) / Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos]
      congr 1
      ring
    calc φ * B ^ 6 / m ≤ φ * B ^ 6 / Real.sqrt x := hm_div
      _ ≤ (64 * φ * x ^ (6 * ε)) / Real.sqrt x := hB_num
      _ = 64 * φ * (x ^ (6 * ε) / Real.sqrt x) := by ring
      _ = 64 * φ * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by rw [hsqrt_eq]
  have hx_m2_le : x ^ (-2 : ℝ) ≤ x ^ (-(1 / 2 : ℝ) + 6 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hBx_pos : 0 ≤ B * x ^ (-2 : ℝ) := mul_nonneg hB (Real.rpow_nonneg hx_pos.le _)
  have h_term2 : R_q0_x1 ≤ x ^ (-(1 / 2 : ℝ) + 6 * ε) :=
    (le_abs_self R_q0_x1).trans (h1.trans hx_m2_le)
  have h_term3 : -(u / v) * R_1_x1 ≤ 2 * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
    have huv_nn : 0 ≤ u / v := div_nonneg hu hv.le
    have hneg : -(u / v) * R_1_x1 ≤ (u / v) * |R_1_x1| := by
      have habs : -R_1_x1 ≤ |R_1_x1| := neg_le_abs R_1_x1
      calc -(u / v) * R_1_x1 = (u / v) * (-R_1_x1) := by ring
        _ ≤ (u / v) * |R_1_x1| := mul_le_mul_of_nonneg_left habs huv_nn
    have h_ux : (u / v) * |R_1_x1| ≤ B * x ^ (-2 : ℝ) :=
      mul_le_mul huv h2 (abs_nonneg _) hB
    have h_2x : B * x ^ (-2 : ℝ) ≤ (2 * x ^ ε) * x ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg hx_pos.le _)
    have h_exp : (2 * x ^ ε) * x ^ (-2 : ℝ) = 2 * x ^ (ε - 2) := by
      rw [mul_assoc, ← Real.rpow_add hx_pos, sub_eq_add_neg]
    have h_cmp : 2 * x ^ (ε - 2) ≤ 2 * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    exact hneg.trans (h_ux.trans (h_2x.trans (h_exp ▸ h_cmp)))
  calc R_q0 = R / (a * v) + R_q0_x1 - (u / v) * R_1_x1 := h_split
    _ = R / (a * v) + R_q0_x1 + (-(u / v) * R_1_x1) := by ring
    _ ≤ 64 * φ * x ^ (-(1 / 2 : ℝ) + 6 * ε) + x ^ (-(1 / 2 : ℝ) + 6 * ε) +
          2 * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by linarith
    _ = (64 * φ + 3) * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by ring

/-- **Proposition 47.1 (integer-to-real passage for `y ≥ 2`, Liu §47 L32816–32822):**
Since `n = ⌊y⌋` satisfies `y ≤ 2 n` and `t := -1/2 + 6ε ∈ (-1, 0)`,
we have `n^t ≤ 2^(-t) * y^t`, `y⁻¹ ≤ y^t`, and
`R_y ≤ (2^(-t) * C₀ + C₁) * y^t`. -/
theorem prop47_1_integer_to_real_passage {y ε C₀ C₁ R_y R_n : ℝ}
    (hy : 2 ≤ y) (hε_pos : 0 < ε) (hε_lt : ε < 1 / 100)
    (hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁)
    (hRn : R_n ≤ C₀ * (Nat.floor y : ℝ) ^ (-(1 / 2 : ℝ) + 6 * ε))
    (hdiff : R_y - R_n ≤ C₁ * y⁻¹) :
    let n : ℝ := (Nat.floor y : ℝ)
    let t : ℝ := -(1 / 2 : ℝ) + 6 * ε
    n ^ t ≤ (2 : ℝ) ^ (-t) * y ^ t ∧
      y⁻¹ ≤ y ^ t ∧
      R_y ≤ ((2 : ℝ) ^ (-t) * C₀ + C₁) * y ^ t := by
  intro n t
  have hy_pos : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hn_ge1 : 1 ≤ n := by
    dsimp only [n]
    have hfl : 2 ≤ Nat.floor y := Nat.le_floor (by exact_mod_cast hy)
    have hflr : (2 : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast hfl
    linarith
  have hn_pos : 0 < n := by linarith
  have hy_lt_succ : y < n + 1 := by
    dsimp only [n]
    exact Nat.lt_floor_add_one y
  have hy_le_2n : y ≤ 2 * n := by linarith
  have ht_neg : t < 0 := by dsimp only [t]; linarith
  have ht_gt_m1 : -1 < t := by dsimp only [t]; linarith
  have h1 : n ^ t ≤ (2 : ℝ) ^ (-t) * y ^ t := by
    have h_pos_exp : 0 ≤ -t := by linarith
    have hy_pow : y ^ (-t) ≤ (2 * n) ^ (-t) :=
      Real.rpow_le_rpow hy_pos.le hy_le_2n h_pos_exp
    have hsplit : (2 * n) ^ (-t) = (2 : ℝ) ^ (-t) * n ^ (-t) :=
      Real.mul_rpow (by norm_num) hn_pos.le
    rw [hsplit] at hy_pow
    have hmul : y ^ (-t) * y ^ t = 1 := by
      rw [← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero]
    have hmul_n : n ^ (-t) * n ^ t = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    have hnt_pos : 0 < n ^ t := Real.rpow_pos_of_pos hn_pos t
    have hyt_pos : 0 < y ^ t := Real.rpow_pos_of_pos hy_pos t
    calc n ^ t = 1 * n ^ t := (one_mul _).symm
      _ = (y ^ (-t) * y ^ t) * n ^ t := by rw [hmul]
      _ ≤ ((2 : ℝ) ^ (-t) * n ^ (-t)) * y ^ t * n ^ t := by
          have := mul_le_mul_of_nonneg_right hy_pow hyt_pos.le
          exact mul_le_mul_of_nonneg_right this hnt_pos.le
      _ = (2 : ℝ) ^ (-t) * y ^ t * (n ^ (-t) * n ^ t) := by ring
      _ = (2 : ℝ) ^ (-t) * y ^ t := by rw [hmul_n, mul_one]
  have h2 : y⁻¹ ≤ y ^ t := by
    rw [← Real.rpow_neg_one y]
    exact Real.rpow_le_rpow_of_exponent_le hy1 ht_gt_m1.le
  have h3 : R_y ≤ ((2 : ℝ) ^ (-t) * C₀ + C₁) * y ^ t := by
    have h_diff' : R_y ≤ R_n + C₁ * y⁻¹ := by linarith
    have h_Rn' : R_n ≤ C₀ * ((2 : ℝ) ^ (-t) * y ^ t) :=
      hRn.trans (mul_le_mul_of_nonneg_left h1 hC₀)
    have h_C1' : C₁ * y⁻¹ ≤ C₁ * y ^ t := mul_le_mul_of_nonneg_left h2 _hC₁
    linarith
  exact ⟨h1, h2, h3⟩

end StageCProp47

end LiuSiegelWeilSchurStageC

#print axioms LiuSiegelWeilSchurStageC.siegel_weil_strict_range_margin
#print axioms LiuSiegelWeilSchurStageC.doubled_seminorm_rapid_decay_bound
#print axioms LiuSiegelWeilSchurStageC.finite_graph_sum_unfolding
#print axioms LiuSiegelWeilSchurStageC.finite_doubling_theta_seesaw
#print axioms LiuSiegelWeilSchurStageC.schurProjector
#print axioms LiuSiegelWeilSchurStageC.schur_projector_self_adjoint
#print axioms LiuSiegelWeilSchurStageC.schur_projector_idempotent
#print axioms LiuSiegelWeilSchurStageC.archimedean_schur_formal_degree_integral
#print axioms LiuSiegelWeilSchurStageC.neumann_series_invertible_of_norm_le_half
#print axioms LiuSiegelWeilSchurStageC.finite_orbit_product_injective
#print axioms LiuSiegelWeilSchurStageC.real_convolution_vanishes_of_lift_zero
#print axioms LiuSiegelWeilSchurStageC.liu_18480_9239_arith
#print axioms LiuSiegelWeilSchurStageC.liu_sec37_no_neg_power_one
#print axioms LiuSiegelWeilSchurStageC.liu_sec37_trinomial_legendre_bound
#print axioms LiuSiegelWeilSchurStageC.liu_sec43_tp9_completion_independent
#print axioms LiuSiegelWeilSchurStageC.liu_sec43_node_covariance_cancel
#print axioms LiuSiegelWeilSchurStageC.liu_sec43_square_rank_and_neg_count
#print axioms LiuSiegelWeilSchurStageC.prop47_1_integer_remainder_bound
#print axioms LiuSiegelWeilSchurStageC.prop47_1_integer_to_real_passage

