import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import LiuTierBMechanisms

/-!
# Arbitrary-Rank Finite Doubling Seesaw and First-Arrow Injectivity (Liu §34.2 & §44.1)

Proves the finite-group Weil doubling seesaw identity, point-support comparison
reduction (`V = id`), `ℓ¹` off-diagonal operator perturbation bound (`‖V f - f‖ ≤ 1/2 ‖f‖`),
and unconditional first-arrow injectivity (`V`, `A`, `B`) for ANY finite group `G`,
ANY finite right `G`-set `O`, ANY unitary character `χ : G →* ℂ`, and ANY kernel `Φ : O → ℂ`,
directly feeding `LiuTierBMechanisms.first_arrow_injective_of_perturbation`.
-/

open scoped BigOperators

namespace LiuDoublingSeesaw

private lemma euclidean_sum_apply {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : Finset α) (F : α → EuclideanSpace ℂ ι) (i : ι) :
    (∑ u ∈ s, F u) i = ∑ u ∈ s, F u i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    rw [Finset.sum_insert hu, PiLp.add_apply, ih, Finset.sum_insert hu]

section FiniteDoubling

variable {G O : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype O]

/-- Source theta-lift map `(A f)(x) = w₀⁻¹ ∑_{g ∈ G} conj(χ g) Φ(act x g) f g`
on `EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ O`. -/
noncomputable def thetaLift
    (act : O → G → O) (χ : G → ℂ) (Φ : O → ℂ) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ O where
  toFun f := WithLp.toLp 2 fun x =>
    ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, starRingEnd ℂ (χ g) * Φ (act x g) * f g
  map_add' f₁ f₂ := by
    ext x
    change ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, starRingEnd ℂ (χ g) * Φ (act x g) * (f₁ g + f₂ g) =
      (((Fintype.card G : ℂ)⁻¹) * ∑ g : G, starRingEnd ℂ (χ g) * Φ (act x g) * f₁ g) +
        (((Fintype.card G : ℂ)⁻¹) * ∑ g : G, starRingEnd ℂ (χ g) * Φ (act x g) * f₂ g)
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  map_smul' c f := by
    ext x
    change ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, starRingEnd ℂ (χ g) * Φ (act x g) * (c * f g) =
      c * (((Fintype.card G : ℂ)⁻¹) * ∑ g : G, starRingEnd ℂ (χ g) * Φ (act x g) * f g)
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring

/-- Doubling convolution kernel `K(u) = conj(χ u) ∑_{x ∈ O} conj(Φ x) Φ(act x u)`. -/
noncomputable def doublingKernel
    (act : O → G → O) (χ : G → ℂ) (Φ : O → ℂ) (u : G) : ℂ :=
  starRingEnd ℂ (χ u) * ∑ x : O, starRingEnd ℂ (Φ x) * Φ (act x u)

/-- Comparison endomorphism `(V f)(g₁) = ∑_{u ∈ G} (K u / C) f(g₁ * u)` on
`EuclideanSpace ℂ G`, where `C = doublingKernel act χ Φ 1`. -/
noncomputable def doublingComparison
    (act : O → G → O) (χ : G → ℂ) (Φ : O → ℂ) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 fun g₁ =>
    ∑ u : G, (doublingKernel act χ Φ u / doublingKernel act χ Φ 1) * f (g₁ * u)
  map_add' f₁ f₂ := by
    ext g₁
    change (∑ u : G, (doublingKernel act χ Φ u / doublingKernel act χ Φ 1) * (f₁ (g₁ * u) + f₂ (g₁ * u))) =
      (∑ u : G, (doublingKernel act χ Φ u / doublingKernel act χ Φ 1) * f₁ (g₁ * u)) +
        (∑ u : G, (doublingKernel act χ Φ u / doublingKernel act χ Φ 1) * f₂ (g₁ * u))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  map_smul' c f := by
    ext g₁
    change (∑ u : G, (doublingKernel act χ Φ u / doublingKernel act χ Φ 1) * (c * f (g₁ * u))) =
      c * ∑ u : G, (doublingKernel act χ Φ u / doublingKernel act χ Φ 1) * f (g₁ * u)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring

/-- Adjoint-return endomorphism `B = (C / w₀²) • V` matching `⟪f₁, B f₂⟫ = ⟪A f₁, A f₂⟫`. -/
noncomputable def doublingReturn
    (act : O → G → O) (χ : G → ℂ) (Φ : O → ℂ) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G :=
  (doublingKernel act χ Φ 1 / (Fintype.card G : ℂ) ^ 2) • doublingComparison act χ Φ

omit [DecidableEq G] in
private lemma card_natCast_ne_zero : (Fintype.card G : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero (α := G)

omit [DecidableEq G] in
/-- Core finite doubling seesaw identity (§34.2.1–§34.2.2) in arbitrary rank:
given a bijective right action `act · g : O ≃ O` and a unitary character `χ : G →* ℂ`,
both the unnormalized Euclidean identity `w₀² ⟪A f₁, A f₂⟫ = C ⟪f₁, V f₂⟫` and Liu's
Haar/box normalized identity `w₀ (Bξ⁻¹ ⟪A f₁, A f₂⟫) = (C / Bξ) (w₀⁻¹ ⟪f₁, V f₂⟫)` hold. -/
theorem finite_doubling_seesaw_gram
    (act : O → G → O)
    (hActMul : ∀ x g₁ g₂, act (act x g₁) g₂ = act x (g₁ * g₂))
    (hActBij : ∀ g : G, Function.Bijective (fun x : O => act x g))
    (χ : G →* ℂ) (hχ_unit : ∀ g : G, starRingEnd ℂ (χ g) * χ g = 1)
    (Φ : O → ℂ) {C : ℂ} (hC_def : C = doublingKernel act χ Φ 1) (hC : C ≠ 0)
    (B_ξ : ℂ) (hBξ : B_ξ ≠ 0) :
    let w₀ : ℂ := Fintype.card G
    let A := thetaLift act χ Φ
    let V := doublingComparison act χ Φ
    ∀ f₁ f₂ : EuclideanSpace ℂ G,
      w₀ ^ 2 * inner ℂ (A f₁) (A f₂) = C * inner ℂ f₁ (V f₂) ∧
      w₀ * (B_ξ⁻¹ * inner ℂ (A f₁) (A f₂)) = (C / B_ξ) * (w₀⁻¹ * inner ℂ f₁ (V f₂)) := by
  intro w₀ A V f₁ f₂
  have hw₀ : w₀ ≠ 0 := card_natCast_ne_zero
  have hχ_inv : ∀ g₁ g₂ : G, χ g₁ * starRingEnd ℂ (χ g₂) = starRingEnd ℂ (χ (g₁⁻¹ * g₂)) := by
    intro g₁ g₂
    have hunit : ∀ a : G, starRingEnd ℂ (χ a) = (χ a)⁻¹ :=
      fun a => (inv_eq_of_mul_eq_one_left (hχ_unit a)).symm
    rw [hunit g₂, hunit (g₁⁻¹ * g₂), ← map_inv χ g₂, ← map_inv χ (g₁⁻¹ * g₂),
      mul_inv_rev, inv_inv, map_mul, mul_comm (χ g₂⁻¹) (χ g₁)]
  have hOrbit : ∀ g₁ g₂ : G,
      (∑ x : O, starRingEnd ℂ (Φ (act x g₁)) * Φ (act x g₂)) =
        ∑ y : O, starRingEnd ℂ (Φ y) * Φ (act y (g₁⁻¹ * g₂)) := by
    intro g₁ g₂
    let e : O ≃ O := Equiv.ofBijective (fun x => act x g₁) (hActBij g₁)
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp only [e, Equiv.ofBijective_apply, hActMul, mul_inv_cancel_left]
  have hEuclid : w₀ ^ 2 * inner ℂ (A f₁) (A f₂) = C * inner ℂ f₁ (V f₂) := by
    have hLHS :
        w₀ ^ 2 * inner ℂ (A f₁) (A f₂) =
          ∑ g₁ : G, starRingEnd ℂ (f₁ g₁) *
            ∑ g₂ : G, doublingKernel act χ Φ (g₁⁻¹ * g₂) * f₂ g₂ := by
      simp only [A, thetaLift, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
        RCLike.inner_apply]
      have hterm : ∀ x : O,
          starRingEnd ℂ (w₀⁻¹ * ∑ g₁ : G, starRingEnd ℂ (χ g₁) * Φ (act x g₁) * f₁ g₁) *
              (w₀⁻¹ * ∑ g₂ : G, starRingEnd ℂ (χ g₂) * Φ (act x g₂) * f₂ g₂) =
            (starRingEnd ℂ w₀⁻¹ * w₀⁻¹) *
              ∑ g₁ : G, ∑ g₂ : G,
                starRingEnd ℂ (f₁ g₁) * (χ g₁ * starRingEnd ℂ (χ g₂)) *
                  (starRingEnd ℂ (Φ (act x g₁)) * Φ (act x g₂)) * f₂ g₂ := by
        intro x
        rw [map_mul, map_sum]
        have hstep :
            (starRingEnd ℂ w₀⁻¹ *
                ∑ g₁ : G, starRingEnd ℂ (starRingEnd ℂ (χ g₁) * Φ (act x g₁) * f₁ g₁)) *
                (w₀⁻¹ * ∑ g₂ : G, starRingEnd ℂ (χ g₂) * Φ (act x g₂) * f₂ g₂) =
              (starRingEnd ℂ w₀⁻¹ * w₀⁻¹) *
                ∑ g₁ : G,
                  starRingEnd ℂ (starRingEnd ℂ (χ g₁) * Φ (act x g₁) * f₁ g₁) *
                    ∑ g₂ : G, starRingEnd ℂ (χ g₂) * Φ (act x g₂) * f₂ g₂ := by
          have hpull :
              (starRingEnd ℂ w₀⁻¹ *
                  ∑ g₁ : G, starRingEnd ℂ (starRingEnd ℂ (χ g₁) * Φ (act x g₁) * f₁ g₁)) *
                  (w₀⁻¹ * ∑ g₂ : G, starRingEnd ℂ (χ g₂) * Φ (act x g₂) * f₂ g₂) =
                (starRingEnd ℂ w₀⁻¹ * w₀⁻¹) *
                  ((∑ g₁ : G, starRingEnd ℂ (starRingEnd ℂ (χ g₁) * Φ (act x g₁) * f₁ g₁)) *
                    (∑ g₂ : G, starRingEnd ℂ (χ g₂) * Φ (act x g₂) * f₂ g₂)) := by ring
          rw [hpull, Finset.sum_mul]
        have hinner (g₁ : G) :
            starRingEnd ℂ (starRingEnd ℂ (χ g₁) * Φ (act x g₁) * f₁ g₁) *
                (∑ g₂ : G, starRingEnd ℂ (χ g₂) * Φ (act x g₂) * f₂ g₂) =
              ∑ g₂ : G,
                starRingEnd ℂ (f₁ g₁) * (χ g₁ * starRingEnd ℂ (χ g₂)) *
                  (starRingEnd ℂ (Φ (act x g₁)) * Φ (act x g₂)) * f₂ g₂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g₂ _ => ?_
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        rw [hstep]
        congr 1
        refine Finset.sum_congr rfl fun g₁ _ => hinner g₁
      change w₀ ^ 2 * ∑ x : O,
          (w₀⁻¹ * ∑ g₂ : G, starRingEnd ℂ (χ g₂) * Φ (act x g₂) * f₂ g₂) *
            starRingEnd ℂ (w₀⁻¹ * ∑ g₁ : G, starRingEnd ℂ (χ g₁) * Φ (act x g₁) * f₁ g₁) = _
      have hterm' : ∀ x : O,
          (w₀⁻¹ * ∑ g₂ : G, starRingEnd ℂ (χ g₂) * Φ (act x g₂) * f₂ g₂) *
              starRingEnd ℂ (w₀⁻¹ * ∑ g₁ : G, starRingEnd ℂ (χ g₁) * Φ (act x g₁) * f₁ g₁) =
            (starRingEnd ℂ w₀⁻¹ * w₀⁻¹) *
              ∑ g₁ : G, ∑ g₂ : G,
                starRingEnd ℂ (f₁ g₁) * (χ g₁ * starRingEnd ℂ (χ g₂)) *
                  (starRingEnd ℂ (Φ (act x g₁)) * Φ (act x g₂)) * f₂ g₂ := by
        intro x
        calc
          _ = starRingEnd ℂ (w₀⁻¹ * ∑ g₁ : G, starRingEnd ℂ (χ g₁) * Φ (act x g₁) * f₁ g₁) *
                (w₀⁻¹ * ∑ g₂ : G, starRingEnd ℂ (χ g₂) * Φ (act x g₂) * f₂ g₂) := by ring
          _ = _ := hterm x
      rw [Finset.sum_congr rfl fun x _ => hterm' x, ← Finset.mul_sum]
      have hw0_real : starRingEnd ℂ w₀ = w₀ := by simp [w₀]
      have hscale : w₀ ^ 2 * (starRingEnd ℂ w₀⁻¹ * w₀⁻¹) = 1 := by
        rw [map_inv₀, hw0_real]
        field_simp [hw₀]
      rw [← mul_assoc, hscale, one_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      calc
        (∑ x : O,
            starRingEnd ℂ (f₁ g₁) * (χ g₁ * starRingEnd ℂ (χ g₂)) *
              (starRingEnd ℂ (Φ (act x g₁)) * Φ (act x g₂)) * f₂ g₂)
            = starRingEnd ℂ (f₁ g₁) *
                ((χ g₁ * starRingEnd ℂ (χ g₂)) *
                  (∑ x : O, starRingEnd ℂ (Φ (act x g₁)) * Φ (act x g₂))) * f₂ g₂ := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = starRingEnd ℂ (f₁ g₁) * (doublingKernel act χ Φ (g₁⁻¹ * g₂) * f₂ g₂) := by
              rw [hχ_inv g₁ g₂, hOrbit g₁ g₂, doublingKernel]
              ring
    have hRHS :
        C * inner ℂ f₁ (V f₂) =
          ∑ g₁ : G, starRingEnd ℂ (f₁ g₁) *
            ∑ g₂ : G, doublingKernel act χ Φ (g₁⁻¹ * g₂) * f₂ g₂ := by
      simp only [V, doublingComparison, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
        RCLike.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      have hsub :
          (∑ u : G, (doublingKernel act χ Φ u / doublingKernel act χ Φ 1) * f₂ (g₁ * u)) =
            ∑ g₂ : G, (doublingKernel act χ Φ (g₁⁻¹ * g₂) / C) * f₂ g₂ := by
        rw [← hC_def]
        exact Fintype.sum_equiv (Equiv.mulLeft g₁) _ _ fun u => by simp
      change C * ((∑ u : G, (doublingKernel act χ Φ u / doublingKernel act χ Φ 1) * f₂ (g₁ * u)) *
          starRingEnd ℂ (f₁ g₁)) = _
      rw [hsub]
      calc
        C * ((∑ g₂ : G, (doublingKernel act χ Φ (g₁⁻¹ * g₂) / C) * f₂ g₂) *
            starRingEnd ℂ (f₁ g₁))
            = starRingEnd ℂ (f₁ g₁) *
                ∑ g₂ : G, C * ((doublingKernel act χ Φ (g₁⁻¹ * g₂) / C) * f₂ g₂) := by
                rw [mul_comm _ (starRingEnd ℂ (f₁ g₁)), ← mul_assoc, mul_comm C (starRingEnd ℂ (f₁ g₁)),
                  mul_assoc, Finset.mul_sum]
        _ = starRingEnd ℂ (f₁ g₁) *
              ∑ g₂ : G, doublingKernel act χ Φ (g₁⁻¹ * g₂) * f₂ g₂ := by
              congr 1
              refine Finset.sum_congr rfl fun g₂ _ => ?_
              field_simp [hC]
        _ = ∑ g₂ : G, starRingEnd ℂ (f₁ g₁) * (doublingKernel act χ Φ (g₁⁻¹ * g₂) * f₂ g₂) := by
              rw [Finset.mul_sum]
    exact hLHS.trans hRHS.symm
  refine ⟨hEuclid, ?_⟩
  have hnorm : w₀ * (B_ξ⁻¹ * inner ℂ (A f₁) (A f₂)) =
      (w₀ ^ 2 * inner ℂ (A f₁) (A f₂)) * (w₀⁻¹ * B_ξ⁻¹) := by
    field_simp [hw₀, hBξ]
  rw [hnorm, hEuclid]
  field_simp [hw₀, hBξ]

/-- Liu §34.2.1 point-support lemma: when `Φ = 1_{x₀}` on a point with trivial stabilizer
(`∀ g, act x₀ g = x₀ → g = 1`) and `χ 1 = 1`, the doubling constant is `1`, `V = id`,
and `w₀² ⟪A f₁, A f₂⟫ = ⟪f₁, f₂⟫`. -/
theorem point_support_gives_identity_comparison
    (act : O → G → O) [DecidableEq O]
    (hActMul : ∀ x g₁ g₂, act (act x g₁) g₂ = act x (g₁ * g₂))
    (hActOne : ∀ x : O, act x 1 = x)
    (hActBij : ∀ g : G, Function.Bijective (fun x : O => act x g))
    (χ : G →* ℂ) (hχ_unit : ∀ g : G, starRingEnd ℂ (χ g) * χ g = 1)
    (x₀ : O) (hStab : ∀ g : G, act x₀ g = x₀ → g = 1) :
    let Φ : O → ℂ := fun x => if x = x₀ then 1 else 0
    doublingKernel act χ Φ 1 = 1 ∧
      doublingComparison act χ Φ = LinearMap.id ∧
      ∀ f₁ f₂ : EuclideanSpace ℂ G,
        (Fintype.card G : ℂ) ^ 2 * inner ℂ (thetaLift act χ Φ f₁) (thetaLift act χ Φ f₂) =
          inner ℂ f₁ f₂ := by
  intro Φ
  have hKernel : ∀ u : G, doublingKernel act χ Φ u = if u = 1 then 1 else 0 := by
    intro u
    rw [doublingKernel]
    have hsum :
        (∑ x : O, starRingEnd ℂ (Φ x) * Φ (act x u)) = if u = 1 then 1 else 0 := by
      have hterm : ∀ x : O,
          starRingEnd ℂ (Φ x) * Φ (act x u) =
            if x = x₀ then (if act x₀ u = x₀ then (1 : ℂ) else 0) else 0 := by
        intro x
        by_cases hx : x = x₀
        · rw [hx]
          by_cases hu : act x₀ u = x₀ <;> simp [Φ, hu]
        · simp [Φ, hx]
      rw [Finset.sum_congr rfl fun x _ => hterm x,
        Finset.sum_eq_single x₀ (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ x₀)).elim)]
      by_cases hu1 : u = 1
      · subst hu1
        simp [hActOne x₀]
      · have hneq : act x₀ u ≠ x₀ := fun h => hu1 (hStab u h)
        simp [hu1, hneq]
    rw [hsum]
    by_cases hu1 : u = 1
    · subst hu1
      simp [map_one]
    · simp [hu1]
  have hC1 : doublingKernel act χ Φ 1 = 1 := by simpa using hKernel 1
  have hVid : doublingComparison act χ Φ = LinearMap.id := by
    ext f g₁
    change (∑ u : G, (doublingKernel act χ Φ u / doublingKernel act χ Φ 1) * f (g₁ * u)) = f g₁
    rw [hC1]
    have hterm : ∀ u : G, (doublingKernel act χ Φ u / 1) * f (g₁ * u) =
        if u = 1 then f g₁ else 0 := by
      intro u
      rw [div_one, hKernel u]
      by_cases hu : u = 1
      · subst hu; simp
      · simp [hu]
    rw [Finset.sum_congr rfl fun u _ => hterm u,
      Finset.sum_eq_single (1 : G) (fun u _ hu => by simp [hu]) (fun h => (h (Finset.mem_univ 1)).elim)]
    simp
  refine ⟨hC1, hVid, ?_⟩
  intro f₁ f₂
  have hgram :=
    (finite_doubling_seesaw_gram act hActMul hActBij χ hχ_unit Φ rfl
      (by rw [hC1]; exact one_ne_zero) (1 : ℂ) one_ne_zero f₁ f₂).1
  simpa only [hC1, one_mul, hVid, LinearMap.id_apply] using hgram

/-- On `EuclideanSpace ℂ G`, if the off-diagonal `ℓ¹` kernel mass satisfies
`∑_{u ≠ 1} ‖K u‖ ≤ 1/2 * ‖C‖` (`C ≠ 0`), then `‖V f - f‖ ≤ 1/2 * ‖f‖`. -/
theorem convolution_perturbation_bound_of_offdiag_l1
    (act : O → G → O) (χ : G → ℂ) (Φ : O → ℂ)
    (hC : doublingKernel act χ Φ 1 ≠ 0)
    (hL1 : ∑ u ∈ Finset.univ.erase (1 : G), ‖doublingKernel act χ Φ u‖ ≤
      (1 / 2 : ℝ) * ‖doublingKernel act χ Φ 1‖) :
    ∀ f : EuclideanSpace ℂ G,
      ‖doublingComparison act χ Φ f - f‖ ≤ (1 / 2 : ℝ) * ‖f‖ := by
  intro f
  let C := doublingKernel act χ Φ 1
  let c : G → ℂ := fun u => if u = 1 then 0 else doublingKernel act χ Φ u / C
  let R : G → EuclideanSpace ℂ G → EuclideanSpace ℂ G := fun u v =>
    WithLp.toLp 2 fun g => v (g * u)
  have hR_norm : ∀ u : G, ‖R u f‖ = ‖f‖ := by
    intro u
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight u) _ _ fun _ => rfl
  have hdecomp : doublingComparison act χ Φ f - f = ∑ u : G, c u • R u f := by
    ext g₁
    rw [PiLp.sub_apply, euclidean_sum_apply]
    change (∑ u : G, (doublingKernel act χ Φ u / C) * f (g₁ * u)) - f g₁ =
      ∑ u : G, c u * f (g₁ * u)
    have h1 : f g₁ = ∑ u : G, if u = 1 then f g₁ else 0 := by
      rw [Finset.sum_eq_single (1 : G) (fun u _ hu => by simp [hu])
        (fun h => (h (Finset.mem_univ 1)).elim)]
      simp
    conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u = 1
    · subst hu
      simp only [C, mul_one, c, ↓reduceIte, zero_mul, div_self hC, one_mul, sub_self]
    · simp [c, hu]
  have hsum_norm : ∑ u : G, ‖c u‖ ≤ (1 / 2 : ℝ) := by
    have hsplit : ∑ u : G, ‖c u‖ =
        ‖c 1‖ + ∑ u ∈ Finset.univ.erase (1 : G), ‖c u‖ :=
      (Finset.add_sum_erase Finset.univ (fun u => ‖c u‖) (Finset.mem_univ 1)).symm
    have hc1 : ‖c 1‖ = 0 := by simp [c]
    have herase : ∑ u ∈ Finset.univ.erase (1 : G), ‖c u‖ =
        (∑ u ∈ Finset.univ.erase (1 : G), ‖doublingKernel act χ Φ u‖) / ‖C‖ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : u ≠ 1 := (Finset.mem_erase.mp hu).1
      simp [c, hne]
    rw [hsplit, hc1, zero_add, herase]
    exact (div_le_iff₀ (norm_pos_iff.mpr hC)).mpr (by simpa [C] using hL1)
  calc
    ‖doublingComparison act χ Φ f - f‖
        = ‖∑ u : G, c u • R u f‖ := congrArg norm hdecomp
    _ ≤ ∑ u : G, ‖c u • R u f‖ := norm_sum_le _ _
    _ = ∑ u : G, ‖c u‖ * ‖f‖ := Finset.sum_congr rfl fun u _ => by rw [norm_smul, hR_norm u]
    _ = (∑ u : G, ‖c u‖) * ‖f‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / 2 : ℝ) * ‖f‖ := mul_le_mul_of_nonneg_right hsum_norm (norm_nonneg f)

/-- Combined finite-rank §34.2 + §44.1 closure theorem: under bijective right action,
unitary character `χ`, and `ℓ¹` off-diagonal ratio `≤ 1/2`, `V`, `A`, and `B` are
all unconditionally injective via `LiuTierBMechanisms.first_arrow_injective_of_perturbation`. -/
theorem first_arrow_injective_of_finite_doubling
    (act : O → G → O)
    (hActMul : ∀ x g₁ g₂, act (act x g₁) g₂ = act x (g₁ * g₂))
    (hActBij : ∀ g : G, Function.Bijective (fun x : O => act x g))
    (χ : G →* ℂ) (hχ_unit : ∀ g : G, starRingEnd ℂ (χ g) * χ g = 1)
    (Φ : O → ℂ) (hC : doublingKernel act χ Φ 1 ≠ 0)
    (hL1 : ∑ u ∈ Finset.univ.erase (1 : G), ‖doublingKernel act χ Φ u‖ ≤
      (1 / 2 : ℝ) * ‖doublingKernel act χ Φ 1‖) :
    Function.Injective (doublingComparison act χ Φ) ∧
      Function.Injective (thetaLift act χ Φ) ∧
      Function.Injective (doublingReturn act χ Φ) := by
  let A := thetaLift act χ Φ
  let V := doublingComparison act χ Φ
  let B := doublingReturn act χ Φ
  let C := doublingKernel act χ Φ 1
  let w₀ : ℂ := Fintype.card G
  have hw₀ : w₀ ≠ 0 := card_natCast_ne_zero
  have hEuclid : ∀ f₁ f₂ : EuclideanSpace ℂ G,
      w₀ ^ 2 * inner ℂ (A f₁) (A f₂) = C * inner ℂ f₁ (V f₂) :=
    fun f₁ f₂ => (finite_doubling_seesaw_gram act hActMul hActBij χ hχ_unit Φ rfl hC
      (1 : ℂ) one_ne_zero f₁ f₂).1
  have hB : ∀ f₁ f₂ : EuclideanSpace ℂ G,
      inner ℂ f₁ (B f₂) = inner ℂ (A f₁) (A f₂) := by
    intro f₁ f₂
    dsimp only [B, doublingReturn]
    rw [LinearMap.smul_apply, inner_smul_right]
    change (C / w₀ ^ 2) * inner ℂ f₁ (V f₂) = inner ℂ (A f₁) (A f₂)
    have hE := hEuclid f₁ f₂
    rw [div_mul_eq_mul_div, ← hE]
    field_simp [hw₀]
  exact LiuTierBMechanisms.first_arrow_injective_of_perturbation A V B hC hEuclid
    (convolution_perturbation_bound_of_offdiag_l1 act χ Φ hC hL1) hB

end FiniteDoubling

end LiuDoublingSeesaw
