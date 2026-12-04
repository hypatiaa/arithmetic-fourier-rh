import LiuFirstArrowWordBound
import LiuLatticeReconstruction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Liu First-Arrow Local-to-Gram Closure (arXiv:2611.38136v1 §§34.2.2–34.2.3, §§40.2.2–40.2.4)

Additive closure downstream of `LiuFirstArrowWordBound` and `LiuLatticeReconstruction`.
Zero `sorry`, zero `admit`, zero `RH`/`GRH` assumptions, compiled with `-DwarningAsError=true`
and verified independently by `leanchecker`.

1. **Unitary Return Isometry & Integral Orthonormal Basis (all residue chars including 2):**
   Every finite-rank full-rank self-dual Hermitian lattice `Λ` over an unramified quadratic DVR
   with nonvanishing residue trace and surjective unit norm admits an integral orthonormal basis
   (`hermitian_integral_orthonormal_basis`), any two such lattices are related by an actual
   unitary equivalence (`selfDual_unitary_equivalence`), and every Kneser neighbor `Λ₁` is
   unitarily equivalent to `Λ` (`kneserNeighbor_unitary_equivalence`).
2. **Heisenberg Vacuum Overlap & Word-Weight Power Embedding:**
   Exact vacuum overlap coefficient identity `Δ * |Δ|^{-2} = (conj Δ)⁻¹` with norm `I(γ)^{-d/2}`
   (`heisenberg_vacuum_overlap_complex`, `heisenberg_vacuum_overlap_pos_real`) and exact `k`-th
   power word-reconstruction embedding (`wordWeight_pow`,
   `lattice_word_reconstruction_power_embedding`).
3. **Nongraph Lagrangian Dichotomy & Full-Rank Schrödinger Vanishing:**
   Every maximal isotropic subspace `L ⊂ W ⊕ (-W)` is either the graph of a unitary isometry
   `δ : W ≃ₗ[K] W` or contains a nonzero vector `(c, 0)` in the first factor
   (`lagrangian_dichotomy`), and character invariance `ψ(tr(Z X c)) • Φ = Φ` forces `Φ = 0`
   whenever `X c ≠ 0` (`nongraph_schrodinger_trace_vanishes`).
4. **Archimedean Formal-Degree Positivity & End-to-End First-Arrow Coercivity (`Prop 34.1`):**
   Orthogonal projection `p_λ` gives `d_λ⁻¹ * ‖p_λ P‖^2 > 0` (`formal_degree_projection_pos`)
   and composes with `LocalMoveSystem` word reconstruction and `LiuFirstArrow.chosenWord_operator_bound`
   into `(c / 2) * ‖y‖^2 ≤ ‖U y‖^2` and `Function.Injective U`
   (`end_to_end_first_arrow_coercivity`).
5. **Newton Identities Trace-to-Determinant Bridge (`§34.2.3`, `det R_j = det R_j^W`):**
   Equal eigenvalue power sums `∑ x_i^k = ∑ y_i^k` (`1 ≤ k ≤ n`) force equal elementary
   symmetric polynomials (`esymm_eq_of_pow_sum_eq`), identical monic characteristic polynomials
   (`monic_poly_eq_of_pow_sum_eq`), and equal products/determinants (`prod_eq_of_pow_sum_eq`).

Prepared for `saphir` (Vision seat).
-/

open scoped ENNReal BigOperators InnerProductSpace Matrix

namespace LiuFirstArrowGramClosure

/-! ## Section 1: Integral Orthonormal Basis & Unitary Return Isometry (All Residue Chars) -/

section UnitaryReturnIsometry

open LiuLatticeReconstruction

private lemma herm_add_left {K V : Type*} [Field K] [AddCommGroup V]
    (σ : K ≃+* K) (h : V → V → K)
    (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_symm : ∀ u v, h v u = σ (h u v))
    (u v w : V) : h (u + v) w = h u w + h v w := by
  calc h (u + v) w = σ (h w (u + v)) := h_symm w (u + v)
    _ = σ (h w u + h w v) := by rw [h_add_r w u v]
    _ = σ (h w u) + σ (h w v) := map_add σ _ _
    _ = h u w + h v w := by rw [← h_symm w u, ← h_symm w v]

private lemma herm_smul_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : K ≃+* K) (h : V → V → K)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (h_symm : ∀ u v, h v u = σ (h u v))
    (c : K) (u v : V) : h (c • u) v = σ c * h u v := by
  calc h (c • u) v = σ (h v (c • u)) := h_symm v (c • u)
    _ = σ (c * h v u) := by rw [h_smul_r c v u]
    _ = σ c * σ (h v u) := map_mul σ _ _
    _ = σ c * h u v := by rw [← h_symm v u]

private lemma herm_sub_right {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h : V → V → K)
    (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (u x y : V) : h u (x - y) = h u x - h u y := by
  rw [sub_eq_add_neg, h_add_r, show (-y : V) = (-1 : K) • y by simp, h_smul_r]
  ring

private lemma subring_unit_inv_mem {K : Type*} [Field K] {R : Subring K}
    {u : R} (hu : IsUnit u) : ((u : K)⁻¹) ∈ R := by
  rcases hu with ⟨⟨uval, uinv, h1, _⟩, rfl⟩
  have h1K : (uval : K) * (uinv : K) = 1 := congrArg Subtype.val h1
  have hinv_eq : (uval : K)⁻¹ = (uinv : K) := inv_eq_of_mul_eq_one_right h1K
  rw [hinv_eq]
  exact uinv.2

private lemma dvr_not_mul_isUnit {K : Type*} [Field K] {R : Subring K}
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ)
    {u : R} (hu : ∀ r : R, u ≠ ϖ * r) : IsUnit u := by
  have hlocal : Ideal.span {ϖ} = IsLocalRing.maximalIdeal R :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ).symm
  have hnot_mem : u ∉ IsLocalRing.maximalIdeal R := by
    rw [← hlocal, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    exact hu r hr
  exact (IsLocalRing.notMem_maximalIdeal).mp hnot_mem

private lemma dvr_inv_uniformizer_mul_not_mem {K : Type*} [Field K] {R : Subring K}
    {ϖ : R} (hϖ : Irreducible ϖ)
    {u : R} (hmem : (ϖ : K)⁻¹ * (u : K) ∉ R) : ∀ r : R, u ≠ ϖ * r := by
  intro r hr
  apply hmem
  have hϖ0 : (ϖ : K) ≠ 0 := uniformizer_ne_zero_in_K hϖ
  have huK : (u : K) = (ϖ : K) * (r : K) := congrArg Subtype.val hr
  rw [huK, ← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul]
  exact r.2

private lemma ideal_span_le_jacobson_bot {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) :
    (Ideal.span {ϖ} : Ideal R) ≤ Ideal.jacobson ⊥ := by
  have hmax_span : (Ideal.span {ϖ} : Ideal R).IsMaximal := ideal_span_uniformizer_isMaximal hϖ
  have hjac : Ideal.jacobson (⊥ : Ideal R) =
      sInf {I : Ideal R | (⊥ : Ideal R) ≤ I ∧ I.IsMaximal} := rfl
  rw [hjac]
  refine le_sInf ?_
  intro I hI
  have h1 : I = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hI.2
  have h2 : (Ideal.span {ϖ} : Ideal R) = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal hmax_span
  rw [h1, ← h2]

private lemma exists_not_mem_uniformizer_smul {K : Type*} [Field K] {R : Subring K}
    [IsDiscreteValuationRing R] {V : Type*} [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V] {ϖ : R} (hϖ : Irreducible ϖ)
    {Λ : Submodule R V} (hfg : Λ.FG) (hne : Λ ≠ ⊥) :
    ∃ x ∈ Λ, x ∉ (Ideal.span {ϖ} : Ideal R) • Λ := by
  by_contra h
  push Not at h
  have hle : Λ ≤ (Ideal.span {ϖ} : Ideal R) • Λ := h
  have hbot : Λ = (⊥ : Ideal R) • Λ :=
    Submodule.eq_smul_of_le_smul_of_le_jacobson hfg hle (ideal_span_le_jacobson_bot hϖ)
  rw [Submodule.bot_smul] at hbot
  exact hne hbot

private lemma dvr_inv_mul_notin_of_not_mem_smul {K : Type*} [Field K] {R : Subring K}
    {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    {ϖ : R} (hϖ : Irreducible ϖ) {Λ : Submodule R V} {x : V}
    (hxnot : x ∉ (Ideal.span {ϖ} : Ideal R) • Λ) :
    (ϖ : K)⁻¹ • x ∉ Λ := by
  intro hmem
  apply hxnot
  have hϖ0 : (ϖ : K) ≠ 0 := uniformizer_ne_zero_in_K hϖ
  have hx_eq : x = ϖ • ((ϖ : K)⁻¹ • x) := by
    rw [subring_smul_eq, smul_smul, mul_inv_cancel₀ hϖ0, one_smul]
  rw [hx_eq]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton ϖ)) hmem

/-- Every nonzero finitely generated self-dual Hermitian lattice over an unramified quadratic DVR
(valid in all residue characteristics, including char `2`) contains a vector whose Hermitian norm
is a unit in `R`. -/
theorem exists_unit_norm_vector_of_selfDual {K : Type*} [Field K] {R : Subring K}
    [IsDiscreteValuationRing R]
    {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    {ϖ : R} (hϖ : Irreducible ϖ)
    (σ : K ≃+* K) (hσ_idem : ∀ c : K, σ (σ c) = c)
    (hσR : ∀ c ∈ R, σ c ∈ R) (hσϖ : σ (ϖ : K) = (ϖ : K))
    (h : V → V → K)
    (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (h_symm : ∀ u v, h v u = σ (h u v))
    (htr : ∃ t : R, ∀ r : R, (t : K) + σ (t : K) ≠ (ϖ : K) * (r : K))
    {Λ : Submodule R V} (hfg : Λ.FG) (hne : Λ ≠ ⊥)
    (hsd : hermDual σ hσR h h_add_r h_smul_r h_symm Λ = Λ) :
    ∃ v ∈ Λ, ∃ hvv : h v v ∈ R, IsUnit (⟨h v v, hvv⟩ : R) := by
  classical
  have h_add_l := herm_add_left σ h h_add_r h_symm
  have h_smul_l := herm_smul_left σ h h_smul_r h_symm
  obtain ⟨x, hxΛ, hxnot⟩ := exists_not_mem_uniformizer_smul hϖ hfg hne
  have hinv_not : (ϖ : K)⁻¹ • x ∉ Λ := dvr_inv_mul_notin_of_not_mem_smul hϖ hxnot
  rw [← hsd] at hinv_not
  change ¬ (∀ y ∈ Λ, h ((ϖ : K)⁻¹ • x) y ∈ R) at hinv_not
  push Not at hinv_not
  obtain ⟨y, hyΛ, hy_notin⟩ := hinv_not
  have hxx_mem : h x x ∈ R := (hsd.symm ▸ hxΛ) x hxΛ
  have hyy_mem : h y y ∈ R := (hsd.symm ▸ hyΛ) y hyΛ
  have hxy_mem : h x y ∈ R := (hsd.symm ▸ hxΛ) y hyΛ
  let u : R := ⟨h x y, hxy_mem⟩
  have hσinv : σ ((ϖ : K)⁻¹) = (ϖ : K)⁻¹ := by rw [map_inv₀, hσϖ]
  have h_mul_not : (ϖ : K)⁻¹ * (u : K) ∉ R := by
    have heq : h ((ϖ : K)⁻¹ • x) y = (ϖ : K)⁻¹ * h x y := by
      rw [h_smul_l, hσinv]
    rwa [heq] at hy_notin
  have hu_unit : IsUnit u := dvr_not_mul_isUnit hϖ (dvr_inv_uniformizer_mul_not_mem hϖ h_mul_not)
  by_cases hxx_div : ∀ r : R, (⟨h x x, hxx_mem⟩ : R) ≠ ϖ * r
  · exact ⟨x, hxΛ, hxx_mem, dvr_not_mul_isUnit hϖ hxx_div⟩
  · by_cases hyy_div : ∀ r : R, (⟨h y y, hyy_mem⟩ : R) ≠ ϖ * r
    · exact ⟨y, hyΛ, hyy_mem, dvr_not_mul_isUnit hϖ hyy_div⟩
    · push Not at hxx_div hyy_div
      rcases hxx_div with ⟨rx, hrx⟩
      rcases hyy_div with ⟨ry, hry⟩
      rcases htr with ⟨t, ht⟩
      let uinv : R := ⟨(u : K)⁻¹, subring_unit_inv_mem hu_unit⟩
      let aR : R := ⟨σ ((t : K) * (uinv : K)), hσR _ (mul_mem t.2 uinv.2)⟩
      let v : V := aR • x + y
      have hvΛ : v ∈ Λ := Λ.add_mem (Λ.smul_mem aR hxΛ) hyΛ
      have hvv_mem : h v v ∈ R := (hsd.symm ▸ hvΛ) v hvΛ
      refine ⟨v, hvΛ, hvv_mem, dvr_not_mul_isUnit hϖ ?_⟩
      intro rv hrv
      have hrxK : h x x = (ϖ : K) * (rx : K) := congrArg Subtype.val hrx
      have hryK : h y y = (ϖ : K) * (ry : K) := congrArg Subtype.val hry
      have hrvK : h v v = (ϖ : K) * (rv : K) := congrArg Subtype.val hrv
      have ha_prod : σ (aR : K) * h x y = (t : K) := by
        have haK : (aR : K) = σ ((t : K) * (u : K)⁻¹) := rfl
        rw [haK, hσ_idem]
        have hu0 : h x y ≠ 0 := by
          intro hz
          apply h_mul_not
          change (ϖ : K)⁻¹ * h x y ∈ R
          rw [hz, mul_zero]
          exact zero_mem R
        calc ((t : K) * (h x y)⁻¹) * h x y = (t : K) * ((h x y)⁻¹ * h x y) := by ring
          _ = (t : K) * 1 := by rw [inv_mul_cancel₀ hu0]
          _ = (t : K) := mul_one _
      have hyx_eq : h y x = σ (h x y) := h_symm x y
      have h_expand : h v v =
          (σ (aR : K) * (aR : K)) * h x x + (σ (aR : K) * h x y + (aR : K) * σ (h x y)) + h y y := by
        change h (aR • x + y) (aR • x + y) = _
        rw [h_add_l, h_add_r, h_add_r, subring_smul_eq aR x, h_smul_l, h_smul_r, h_smul_r,
          h_smul_l, hyx_eq]
        ring
      have hconj_term : (aR : K) * σ (h x y) = σ (t : K) := by
        have h1 := congrArg σ ha_prod
        rw [map_mul, hσ_idem] at h1
        exact h1
      let aNorm : R := ⟨σ (aR : K), hσR _ aR.2⟩ * aR
      let r_sum : R := rv - (aNorm * rx + ry)
      have h_contra : (t : K) + σ (t : K) = (ϖ : K) * (r_sum : K) := by
        have hx_rhs : h v v =
            (σ (aR : K) * (aR : K)) * ((ϖ : K) * (rx : K)) + ((t : K) + σ (t : K)) +
              (ϖ : K) * (ry : K) := by
          rw [h_expand, ha_prod, hconj_term, hrxK, hryK]
        have hr_sumK : (r_sum : K) =
            (rv : K) - ((σ (aR : K) * (aR : K)) * (rx : K) + (ry : K)) := rfl
        calc (t : K) + σ (t : K)
            = h v v - ((σ (aR : K) * (aR : K)) * ((ϖ : K) * (rx : K)) + (ϖ : K) * (ry : K)) := by
              rw [hx_rhs]; ring
          _ = (ϖ : K) * ((rv : K) - ((σ (aR : K) * (aR : K)) * (rx : K) + (ry : K))) := by
              rw [hrvK]; ring
          _ = (ϖ : K) * (r_sum : K) := by rw [hr_sumK]
      exact ht r_sum h_contra

/-- Under residue trace nonvanishing and norm surjectivity for fixed units, any nonzero FG
self-dual Hermitian lattice contains an integral vector `e ∈ Λ` with `h e e = 1`. -/
theorem exists_unit_vector_of_selfDual {K : Type*} [Field K] {R : Subring K}
    [IsDiscreteValuationRing R]
    {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    {ϖ : R} (hϖ : Irreducible ϖ)
    (σ : K ≃+* K) (hσ_idem : ∀ c : K, σ (σ c) = c)
    (hσR : ∀ c ∈ R, σ c ∈ R) (hσϖ : σ (ϖ : K) = (ϖ : K))
    (h : V → V → K)
    (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (h_symm : ∀ u v, h v u = σ (h u v))
    (htr : ∃ t : R, ∀ r : R, (t : K) + σ (t : K) ≠ (ϖ : K) * (r : K))
    (hnm : ∀ u : R, IsUnit u → σ (u : K) = (u : K) →
      ∃ c : R, IsUnit c ∧ σ (c : K) * (c : K) = (u : K))
    {Λ : Submodule R V} (hfg : Λ.FG) (hne : Λ ≠ ⊥)
    (hsd : hermDual σ hσR h h_add_r h_smul_r h_symm Λ = Λ) :
    ∃ e ∈ Λ, h e e = 1 := by
  obtain ⟨v, hvΛ, hvv_mem, hvv_unit⟩ :=
    exists_unit_norm_vector_of_selfDual hϖ σ hσ_idem hσR hσϖ h h_add_r h_smul_r h_symm htr hfg hne hsd
  have hfixed : σ ((⟨h v v, hvv_mem⟩ : R) : K) = h v v := (h_symm v v).symm
  obtain ⟨c, hc_unit, hc_nm⟩ := hnm ⟨h v v, hvv_mem⟩ hvv_unit hfixed
  let cinv : R := ⟨(c : K)⁻¹, subring_unit_inv_mem hc_unit⟩
  let e : V := cinv • v
  have heΛ : e ∈ Λ := Λ.smul_mem cinv hvΛ
  have hc0 : (c : K) ≠ 0 := fun hz => hc_unit.ne_zero (ZeroMemClass.coe_eq_zero.mp hz)
  have hσc0 : σ (c : K) ≠ 0 := fun hz => hc0 ((map_eq_zero σ).mp hz)
  have hee : h e e = 1 := by
    have h_smul_l := herm_smul_left σ h h_smul_r h_symm
    have hcinvK : (cinv : K) = (c : K)⁻¹ := rfl
    have hnormK : h v v = σ (c : K) * (c : K) := hc_nm.symm
    calc h (cinv • v) (cinv • v)
        = σ (cinv : K) * ((cinv : K) * h v v) := by
          rw [subring_smul_eq cinv v, h_smul_l, h_smul_r]
      _ = (σ (c : K))⁻¹ * ((c : K)⁻¹ * (σ (c : K) * (c : K))) := by
          rw [hcinvK, map_inv₀, hnormK]
      _ = 1 := by field_simp [hσc0, hc0]
  exact ⟨e, heΛ, hee⟩

private def orthSubspaceK {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (h : V → V → K) (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v) (e : V) : Submodule K V where
  carrier := {w : V | h e w = 0}
  zero_mem' := by simpa [zero_smul] using h_smul_r 0 e 0
  add_mem' := fun ha hb => by show h e (_ + _) = 0; rw [h_add_r, ha, hb, add_zero]
  smul_mem' := fun c _ ha => by show h e (c • _) = 0; rw [h_smul_r, ha, mul_zero]

private lemma selfDual_fg_submodule {R V W : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : W →ₗ[R] V) (hf : Function.Injective f)
    {Λ : Submodule R V} (hfg : Λ.FG)
    {Λ' : Submodule R W} (hle : ∀ w ∈ Λ', f w ∈ Λ) : Λ'.FG := by
  let _ : Module.Finite R Λ := Module.Finite.iff_fg.mpr hfg
  let _ : IsNoetherian R Λ := isNoetherian_of_isNoetherianRing_of_finite R Λ
  let N : Submodule R Λ :=
    { carrier := {x : Λ | ∃ w ∈ Λ', f w = x.1}
      zero_mem' := ⟨0, Λ'.zero_mem, map_zero f⟩
      add_mem' := by
        rintro _ _ ⟨w₁, hw₁, heq₁⟩ ⟨w₂, hw₂, heq₂⟩
        exact ⟨w₁ + w₂, Λ'.add_mem hw₁ hw₂, by simp [map_add, heq₁, heq₂]⟩
      smul_mem' := by
        rintro r _ ⟨w, hw, heq⟩
        exact ⟨r • w, Λ'.smul_mem r hw, by simp [map_smul, heq]⟩ }
  have hNfg : N.FG := IsNoetherian.noetherian N
  rcases hNfg with ⟨s, hs⟩
  classical
  have hmem : ∀ x ∈ s, ∃ w ∈ Λ', f w = x.1 := fun x hx => by
    have hxs : x ∈ Submodule.span R (s : Set Λ) := Submodule.subset_span hx
    rw [hs] at hxs
    exact hxs
  choose g hgΛ hg_eq using hmem
  let t : Finset W := s.attach.image (fun x => g x.1 x.2)
  refine ⟨t, le_antisymm ?_ ?_⟩
  · show Submodule.span R (t : Set W) ≤ Λ'
    rw [Submodule.span_le]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
    exact hgΛ x.1 x.2
  · show Λ' ≤ Submodule.span R (t : Set W)
    intro w hw
    have hxN : (⟨f w, hle w hw⟩ : Λ) ∈ N := ⟨w, hw, rfl⟩
    rw [← hs, Submodule.mem_span_finset] at hxN
    rcases hxN with ⟨c, hce⟩
    have hsum_eq : f (∑ x ∈ s.attach, c x.1 • g x.1 x.2) = f w := by
      have hcval := congrArg Subtype.val hce.2
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul] at hcval ⊢
      have hswap : (∑ x ∈ s.attach, c x.1 • f (g x.1 x.2)) = ∑ x ∈ s, c x • (x : V) := by
        calc (∑ x ∈ s.attach, c x.1 • f (g x.1 x.2))
            = ∑ x ∈ s.attach, c x.1 • (x.1 : V) :=
              Finset.sum_congr rfl fun x _ => by rw [hg_eq x.1 x.2]
          _ = ∑ x ∈ s, c x • (x : V) := Finset.sum_attach s (fun x => c x • (x : V))
      rw [hswap, hcval]
    have hw_eq : w = ∑ x ∈ s.attach, c x.1 • g x.1 x.2 := hf hsum_eq.symm
    rw [hw_eq]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_attach s x)))

/-- **Integral orthonormal basis theorem for finite-rank self-dual Hermitian lattices:**
Valid in all residue characteristics (including characteristic `2`) whenever the residue trace
is nontrivial and unit norm on `σ`-fixed units is surjective. -/
theorem hermitian_integral_orthonormal_basis {K : Type*} [Field K] {R : Subring K}
    [IsDiscreteValuationRing R]
    {ϖ : R} (hϖ : Irreducible ϖ)
    (σ : K ≃+* K) (hσ_idem : ∀ c : K, σ (σ c) = c)
    (hσR : ∀ c ∈ R, σ c ∈ R) (hσϖ : σ (ϖ : K) = (ϖ : K))
    (htr : ∃ t : R, ∀ r : R, (t : K) + σ (t : K) ≠ (ϖ : K) * (r : K))
    (hnm : ∀ u : R, IsUnit u → σ (u : K) = (u : K) →
      ∃ c : R, IsUnit c ∧ σ (c : K) * (c : K) = (u : K)) :
    ∀ (r : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
      [FiniteDimensional K V]
      (h : V → V → K)
      (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
      (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
      (h_symm : ∀ u v, h v u = σ (h u v))
      (Λ : Submodule R V),
      Module.finrank K V = r → Λ.FG → Submodule.span K (Λ : Set V) = ⊤ →
      hermDual σ hσR h h_add_r h_smul_r h_symm Λ = Λ →
      ∃ b : Fin r → V, (∀ i, b i ∈ Λ) ∧ Submodule.span R (Set.range b) = Λ ∧
        ∀ i j, h (b i) (b j) = if i = j then 1 else 0 := by
  intro r
  induction r with
  | zero =>
    intro V _ _ _ _ _ h _ _ _ Λ hdim _ _ _
    have hVsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
    refine ⟨Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
    ext v
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0]
    exact ⟨fun _ => Λ.zero_mem, fun _ => Submodule.zero_mem _⟩
  | succ r ih =>
    intro V _ _ _ _ _ h h_add_r h_smul_r h_symm Λ hdim hfg hspan hsd
    have hne : Λ ≠ ⊥ := by
      intro hbot
      have htop : (⊤ : Submodule K V) = ⊥ := by
        rw [← hspan, hbot]
        simp
      have hr0 : Module.finrank K V = 0 := by
        rw [← finrank_top K V, htop, finrank_bot]
      omega
    obtain ⟨e, heΛ, hee⟩ :=
      exists_unit_vector_of_selfDual hϖ σ hσ_idem hσR hσϖ h h_add_r h_smul_r h_symm htr hnm hfg hne hsd
    let V_perp : Submodule K V := orthSubspaceK h h_add_r h_smul_r e
    let instModR : Module R V_perp :=
      { smul := (· • ·)
        one_smul := fun w => Subtype.ext (one_smul R w.1)
        mul_smul := fun r s w => Subtype.ext (mul_smul r s w.1)
        smul_zero := fun r => Subtype.ext (smul_zero r)
        smul_add := fun r u v => Subtype.ext (smul_add r u.1 v.1)
        add_smul := fun r s w => Subtype.ext (add_smul r s w.1)
        zero_smul := fun w => Subtype.ext (by
          change (0 : R) • w.1 = 0
          rw [subring_smul_eq (0 : R) w.1, ZeroMemClass.coe_zero, zero_smul]) }
    let instTower : IsScalarTower R K V_perp :=
      ⟨fun r c w => Subtype.ext (smul_assoc r c w.1)⟩
    let Λ_perp : Submodule R V_perp :=
      { carrier := {w : V_perp | w.1 ∈ Λ}
        zero_mem' := Λ.zero_mem
        add_mem' := fun ha hb => Λ.add_mem ha hb
        smul_mem' := fun c w hw => Λ.smul_mem c hw }
    let h_perp : V_perp → V_perp → K := fun u v => h u.1 v.1
    have h_perp_add : ∀ u v w : V_perp, h_perp u (v + w) = h_perp u v + h_perp u w :=
      fun u v w => h_add_r u.1 v.1 w.1
    have h_perp_smul : ∀ (c : K) (u v : V_perp), h_perp u (c • v) = c * h_perp u v :=
      fun c u v => h_smul_r c u.1 v.1
    have h_perp_symm : ∀ u v : V_perp, h_perp v u = σ (h_perp u v) :=
      fun u v => h_symm u.1 v.1
    have h_sub_r := herm_sub_right h h_add_r h_smul_r
    have he_mem_dual : e ∈ hermDual σ hσR h h_add_r h_smul_r h_symm Λ := hsd.symm ▸ heΛ
    have h_decomp_Λ : ∀ z ∈ Λ, ∃ (a : R) (w : V_perp), w ∈ Λ_perp ∧ z = a • e + w.1 := by
      intro z hz
      let a : R := ⟨h e z, he_mem_dual z hz⟩
      have hw_orth : h e (z - a • e) = 0 := by
        rw [h_sub_r, subring_smul_eq a e, h_smul_r, hee, mul_one]
        exact sub_self _
      let w : V_perp := ⟨z - a • e, hw_orth⟩
      have hwΛ : w ∈ Λ_perp := Λ.sub_mem hz (Λ.smul_mem a heΛ)
      refine ⟨a, w, hwΛ, ?_⟩
      change z = a • e + (z - a • e)
      abel
    have h_perp_sd : @hermDual K _ R V_perp _ _ instModR instTower σ hσR h_perp
        h_perp_add h_perp_smul h_perp_symm Λ_perp = Λ_perp := by
      ext w
      constructor
      · intro hw
        have hw_dual : w.1 ∈ hermDual σ hσR h h_add_r h_smul_r h_symm Λ := by
          intro z hz
          rcases h_decomp_Λ z hz with ⟨a, z0, hz0, rfl⟩
          rw [h_add_r, subring_smul_eq a e, h_smul_r]
          have hwe : h w.1 e = 0 := by
            rw [h_symm e w.1]
            have hew : h e w.1 = 0 := w.2
            rw [hew, map_zero]
          rw [hwe, mul_zero, zero_add]
          exact hw z0 hz0
        rw [hsd] at hw_dual
        exact hw_dual
      · intro hw z hz
        have hwΛ : w.1 ∈ Λ := hw
        exact (hsd.symm ▸ hwΛ) z.1 hz
    let inclR : @LinearMap R R _ _ (RingHom.id R) V_perp V _ _ instModR inferInstance :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfg_perp : Λ_perp.FG :=
      @selfDual_fg_submodule R V V_perp _ _ _ _ _ instModR inclR Subtype.val_injective Λ hfg Λ_perp
        (fun _ hw => hw)
    let proj : V →ₗ[K] V_perp :=
      { toFun := fun v => ⟨v - h e v • e, by
          show h e (v - h e v • e) = 0
          rw [h_sub_r, h_smul_r, hee, mul_one, sub_self]⟩
        map_add' := fun u v => Subtype.ext <| by
          change u + v - h e (u + v) • e = (u - h e u • e) + (v - h e v • e)
          rw [h_add_r, add_smul]
          abel
        map_smul' := fun c u => Subtype.ext <| by
          change c • u - h e (c • u) • e = c • (u - h e u • e)
          rw [h_smul_r, smul_sub, smul_smul] }
    have hproj_mem : ∀ z ∈ Λ, proj z ∈ Λ_perp := by
      intro z hz
      let a : R := ⟨h e z, he_mem_dual z hz⟩
      change z - (a : K) • e ∈ Λ
      rw [← subring_smul_eq a e]
      exact Λ.sub_mem hz (Λ.smul_mem a heΛ)
    have hproj_self : ∀ w : V_perp, proj w.1 = w := fun w => Subtype.ext <| by
      have hw0 : h e w.1 = 0 := w.2
      change w.1 - h e w.1 • e = w.1
      rw [hw0, zero_smul, sub_zero]
    have hspan_perp : Submodule.span K (Λ_perp : Set V_perp) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hwV : w.1 ∈ Submodule.span K (Λ : Set V) := hspan.symm ▸ Submodule.mem_top
      have hmap : proj w.1 ∈ (Submodule.span K (Λ : Set V)).map proj :=
        Submodule.mem_map_of_mem hwV
      rw [Submodule.map_span] at hmap
      have hle : Submodule.span K (proj '' (Λ : Set V)) ≤ Submodule.span K (Λ_perp : Set V_perp) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨z, hz, rfl⟩
        exact Submodule.subset_span (hproj_mem z hz)
      rw [hproj_self w] at hmap
      exact hle hmap
    let decompEquiv : V ≃ₗ[K] K × V_perp :=
      { toFun := fun v => (h e v, proj v)
        invFun := fun p => p.1 • e + p.2.1
        left_inv := fun v => by
          dsimp only
          change (h e v) • e + (v - h e v • e) = v
          abel
        right_inv := fun p => by
          dsimp only
          ext
          · change h e (p.1 • e + p.2.1) = p.1
            rw [h_add_r, h_smul_r, hee, p.2.2]
            ring
          · change (p.1 • e + p.2.1) - h e (p.1 • e + p.2.1) • e = p.2.1
            rw [h_add_r, h_smul_r, hee, p.2.2, mul_one, add_zero]
            abel
        map_add' := fun u v => by
          ext
          · exact h_add_r e u v
          · exact congrArg Subtype.val (proj.map_add u v)
        map_smul' := fun c u => by
          ext
          · exact h_smul_r c e u
          · exact congrArg Subtype.val (proj.map_smul c u) }
    have hdim_eq : Module.finrank K V = Module.finrank K (K × V_perp) :=
      decompEquiv.finrank_eq
    have hdim_prod : Module.finrank K (K × V_perp) =
        Module.finrank K K + Module.finrank K V_perp :=
      Module.finrank_prod
    have hdim_perp : Module.finrank K V_perp = r := by
      rw [Module.finrank_self K] at hdim_prod
      omega
    obtain ⟨b0, hb0Λ, hb0_span, hb0_orth⟩ :=
      @ih V_perp inferInstance inferInstance instModR instTower inferInstance
        h_perp h_perp_add h_perp_smul h_perp_symm Λ_perp hdim_perp hfg_perp hspan_perp h_perp_sd
    let b : Fin (r + 1) → V := Fin.cons e (fun i => (b0 i).1)
    refine ⟨b, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases heΛ ?_ i
      intro j
      exact hb0Λ j
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.cases heΛ ?_ i
        intro j
        exact hb0Λ j
      · intro z hz
        rcases h_decomp_Λ z hz with ⟨a, w, hwΛ, rfl⟩
        have hw_span : w ∈ @Submodule.span R V_perp _ _ instModR (Set.range b0) :=
          hb0_span.symm ▸ hwΛ
        have ha_mem : a • e ∈ Submodule.span R (Set.range b) :=
          Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
        have hmap_sub :
            (@Submodule.span R V_perp _ _ instModR (Set.range b0)).map inclR ≤
              Submodule.span R (Set.range b) := by
          rw [Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact Submodule.subset_span ⟨i.succ, rfl⟩
        have hw_in : (w : V) ∈ Submodule.span R (Set.range b) :=
          hmap_sub (Submodule.mem_map_of_mem hw_span)
        exact Submodule.add_mem _ ha_mem hw_in
    · intro i j
      refine Fin.cases ?_ (fun i0 => ?_) i
      · refine Fin.cases ?_ (fun j0 => ?_) j
        · simpa [b] using hee
        · simp only [b, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j0).symm, ↓reduceIte]
          exact (b0 j0).2
      · refine Fin.cases ?_ (fun j0 => ?_) j
        · simp only [b, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          rw [h_symm e (b0 i0).1, (b0 i0).2, map_zero]
        · simp only [b, Fin.cons_succ, Fin.succ_inj]
          exact hb0_orth i0 j0

private lemma hermitian_orthonormal_linearIndependent {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (h : V → V → K)
    (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    {r : ℕ} (b : Fin r → V)
    (horth : ∀ i j, h (b i) (b j) = if i = j then 1 else 0) :
    LinearIndependent K b := by
  have h_sum_r : ∀ (s : Finset (Fin r)) (u : V) (f : Fin r → V),
      h u (∑ i ∈ s, f i) = ∑ i ∈ s, h u (f i) := by
    intro s u f
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa [zero_smul] using h_smul_r 0 u 0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, h_add_r, ih, Finset.sum_insert hi]
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 : h (b j) (∑ i : Fin r, g i • b i) = 0 := by
    rw [hg]
    simpa [zero_smul] using h_smul_r 0 (b j) 0
  rw [h_sum_r Finset.univ (b j) (fun i => g i • b i)] at h0
  simp_rw [h_smul_r, horth] at h0
  simpa using h0

/-- **Unitary equivalence between any two full-rank self-dual Hermitian lattices:**
Constructs an explicit `K`-linear unitary equivalence `ρ : V ≃ₗ[K] V` preserving `h` and mapping
`Λ₁` onto `Λ₂`. -/
theorem selfDual_unitary_equivalence {K : Type*} [Field K] {R : Subring K}
    [IsDiscreteValuationRing R]
    {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    [FiniteDimensional K V]
    {ϖ : R} (hϖ : Irreducible ϖ)
    (σ : K ≃+* K) (hσ_idem : ∀ c : K, σ (σ c) = c)
    (hσR : ∀ c ∈ R, σ c ∈ R) (hσϖ : σ (ϖ : K) = (ϖ : K))
    (htr : ∃ t : R, ∀ r : R, (t : K) + σ (t : K) ≠ (ϖ : K) * (r : K))
    (hnm : ∀ u : R, IsUnit u → σ (u : K) = (u : K) →
      ∃ c : R, IsUnit c ∧ σ (c : K) * (c : K) = (u : K))
    (h : V → V → K)
    (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (h_symm : ∀ u v, h v u = σ (h u v))
    (Λ₁ Λ₂ : Submodule R V)
    (hfg₁ : Λ₁.FG) (hspan₁ : Submodule.span K (Λ₁ : Set V) = ⊤)
    (hsd₁ : hermDual σ hσR h h_add_r h_smul_r h_symm Λ₁ = Λ₁)
    (hfg₂ : Λ₂.FG) (hspan₂ : Submodule.span K (Λ₂ : Set V) = ⊤)
    (hsd₂ : hermDual σ hσR h h_add_r h_smul_r h_symm Λ₂ = Λ₂) :
    ∃ ρ : V ≃ₗ[K] V, (∀ u v : V, h (ρ u) (ρ v) = h u v) ∧ (∀ v : V, v ∈ Λ₁ ↔ ρ v ∈ Λ₂) := by
  let r := Module.finrank K V
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hVsub : Subsingleton V := Module.finrank_zero_iff.mp hr0
    refine ⟨LinearEquiv.refl K V, fun u v => rfl, fun v => ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0]
    exact ⟨fun _ => Λ₂.zero_mem, fun _ => Λ₁.zero_mem⟩
  · let _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hrpos
    obtain ⟨b₁, hb₁Λ, hb₁_span, hb₁_orth⟩ :=
      hermitian_integral_orthonormal_basis hϖ σ hσ_idem hσR hσϖ htr hnm
        r h h_add_r h_smul_r h_symm Λ₁ rfl hfg₁ hspan₁ hsd₁
    obtain ⟨b₂, hb₂Λ, hb₂_span, hb₂_orth⟩ :=
      hermitian_integral_orthonormal_basis hϖ σ hσ_idem hσR hσϖ htr hnm
        r h h_add_r h_smul_r h_symm Λ₂ rfl hfg₂ hspan₂ hsd₂
    have hli₁ : LinearIndependent K b₁ :=
      hermitian_orthonormal_linearIndependent h h_add_r h_smul_r b₁ hb₁_orth
    have hli₂ : LinearIndependent K b₂ :=
      hermitian_orthonormal_linearIndependent h h_add_r h_smul_r b₂ hb₂_orth
    let B₁ : Module.Basis (Fin r) K V :=
      basisOfLinearIndependentOfCardEqFinrank hli₁ (by simp [r])
    let B₂ : Module.Basis (Fin r) K V :=
      basisOfLinearIndependentOfCardEqFinrank hli₂ (by simp [r])
    let ρ : V ≃ₗ[K] V := B₁.equiv B₂ (Equiv.refl (Fin r))
    have hB₁_coe : ∀ i : Fin r, B₁ i = b₁ i := fun i => by
      simp [B₁, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hB₂_coe : ∀ i : Fin r, B₂ i = b₂ i := fun i => by
      simp [B₂, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hρb : ∀ i : Fin r, ρ (b₁ i) = b₂ i := fun i => by
      dsimp only [ρ]
      rw [← hB₁_coe i]
      simp only [Module.Basis.equiv_apply, Equiv.refl_apply, hB₂_coe]
    have h_sum_r : ∀ (u : V) (f : Fin r → V),
        h u (∑ i : Fin r, f i) = ∑ i : Fin r, h u (f i) := by
      intro u f
      classical
      have aux : ∀ s : Finset (Fin r), h u (∑ i ∈ s, f i) = ∑ i ∈ s, h u (f i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; simpa [zero_smul] using h_smul_r 0 u 0
        | @insert i s hi ih => rw [Finset.sum_insert hi, h_add_r, ih, Finset.sum_insert hi]
      exact aux Finset.univ
    have h_sum_l : ∀ (f : Fin r → V) (v : V),
        h (∑ i : Fin r, f i) v = ∑ i : Fin r, h (f i) v := by
      intro f v
      rw [h_symm v _, h_sum_r v f, map_sum]
      refine Finset.sum_congr rfl fun i _ => (h_symm v (f i)).symm
    have h_smul_l := herm_smul_left σ h h_smul_r h_symm
    have hiso : ∀ u v : V, h (ρ u) (ρ v) = h u v := by
      intro u v
      have hu : u = ∑ i : Fin r, B₁.repr u i • b₁ i := by
        have hsum := (B₁.sum_repr u).symm
        simpa [hB₁_coe] using hsum
      have hv : v = ∑ j : Fin r, B₁.repr v j • b₁ j := by
        have hsum := (B₁.sum_repr v).symm
        simpa [hB₁_coe] using hsum
      conv_lhs => rw [hu, hv, map_sum, map_sum]
      simp_rw [map_smul, hρb, h_sum_l, h_sum_r, h_smul_l, h_smul_r, hb₂_orth]
      conv_rhs => rw [hu, hv]
      simp_rw [h_sum_l, h_sum_r, h_smul_l, h_smul_r, hb₁_orth]
    have hlat : ∀ v : V, v ∈ Λ₁ ↔ ρ v ∈ Λ₂ := by
      let ρR : V →ₗ[R] V :=
        { toFun := ρ
          map_add' := ρ.map_add
          map_smul' := fun c v => by
            change ρ (c • v) = c • ρ v
            rw [subring_smul_eq c v, subring_smul_eq c (ρ v), ρ.map_smul] }
      have hmap : Λ₁.map ρR = Λ₂ := by
        rw [← hb₁_span, Submodule.map_span, ← Set.range_comp, ← hb₂_span]
        congr 1
        ext y
        simp only [Set.mem_range, Function.comp_apply, ρR, LinearMap.coe_mk, AddHom.coe_mk]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hi, hρb i]⟩, fun ⟨i, hi⟩ => ⟨i, by rw [hρb i, hi]⟩⟩
      intro v
      constructor
      · intro hv
        rw [← hmap]
        exact Submodule.mem_map_of_mem hv
      · intro hρv
        rw [← hmap, Submodule.mem_map] at hρv
        rcases hρv with ⟨u, hu, hu_eq⟩
        have hu_eq' : ρ u = ρ v := hu_eq
        rw [ρ.injective hu_eq'] at hu
        exact hu
    exact ⟨ρ, hiso, hlat⟩

/-- **Unitary return isometry for every actual Kneser neighbor (Liu pp. 381, 479):**
Every Kneser neighbor `Λ₁ = kneserNeighbor Λ x` of a finite-rank full-rank self-dual
Hermitian lattice `Λ` is returned to `Λ` by an actual unitary equivalence `ρ ∈ U(V, h)`. -/
theorem kneserNeighbor_unitary_equivalence {K : Type*} [Field K] {R : Subring K}
    [IsDiscreteValuationRing R]
    {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    [FiniteDimensional K V]
    {ϖ : R} (hϖ : Irreducible ϖ)
    (σ : K ≃+* K) (hσ_idem : ∀ c : K, σ (σ c) = c)
    (hσR : ∀ c ∈ R, σ c ∈ R) (hσϖ : σ (ϖ : K) = (ϖ : K))
    (htr : ∃ t : R, ∀ r : R, (t : K) + σ (t : K) ≠ (ϖ : K) * (r : K))
    (hnm : ∀ u : R, IsUnit u → σ (u : K) = (u : K) →
      ∃ c : R, IsUnit c ∧ σ (c : K) * (c : K) = (u : K))
    (h : V → V → K)
    (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (h_symm : ∀ u v, h v u = σ (h u v))
    (Λ : Submodule R V)
    (hfg : Λ.FG) (hspan : Submodule.span K (Λ : Set V) = ⊤)
    (hsd : hermDual σ hσR h h_add_r h_smul_r h_symm Λ = Λ)
    {x : V} (hx_not : x ∉ Λ) (hϖx : ϖ • x ∈ Λ) (hxx : h x x ∈ R) :
    ∃ ρ : V ≃ₗ[K] V, (∀ u v : V, h (ρ u) (ρ v) = h u v) ∧
      (∀ v : V, v ∈ kneserNeighbor h_add_r h_smul_r Λ x ↔ ρ v ∈ Λ) := by
  let Λ₁ := kneserNeighbor h_add_r h_smul_r Λ x
  have hsd₁ : hermDual σ hσR h h_add_r h_smul_r h_symm Λ₁ = Λ₁ :=
    kneserNeighbor_selfDual hϖ σ hσ_idem hσR hσϖ h h_add_r h_smul_r h_symm hsd hx_not hϖx hxx
  have hcore_fg : (kneserCore h_add_r h_smul_r Λ x).FG :=
    selfDual_fg_submodule LinearMap.id Function.injective_id hfg (fun _ hz => hz.1)
  have hfg₁ : Λ₁.FG := hcore_fg.sup (Submodule.fg_span_singleton x)
  have hϖΛ_le : ∀ z ∈ Λ, ϖ • z ∈ Λ₁ := by
    intro z hz
    apply Submodule.mem_sup_left
    refine ⟨Λ.smul_mem ϖ hz, ?_⟩
    show h x (ϖ • z) ∈ R
    rw [subring_smul_eq ϖ z, h_smul_r]
    have hϖxR : h (ϖ • x) z ∈ R := (hsd.symm ▸ hϖx) z hz
    have h_smul_l := herm_smul_left σ h h_smul_r h_symm
    rw [subring_smul_eq ϖ x, h_smul_l, hσϖ] at hϖxR
    exact hϖxR
  have hspan₁ : Submodule.span K (Λ₁ : Set V) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v ∈ Submodule.span K (Λ : Set V) := hspan.symm ▸ Submodule.mem_top
    have hϖ0 : (ϖ : K) ≠ 0 := uniformizer_ne_zero_in_K hϖ
    have hmap : ∀ u ∈ Λ, (u : V) ∈ Submodule.span K (Λ₁ : Set V) := fun u hu => by
      have hu1 : ϖ • u ∈ Λ₁ := hϖΛ_le u hu
      have hu_eq : u = (ϖ : K)⁻¹ • (ϖ • u : V) := by
        rw [subring_smul_eq ϖ u, smul_smul, inv_mul_cancel₀ hϖ0, one_smul]
      rw [hu_eq]
      exact Submodule.smul_mem _ (ϖ : K)⁻¹ (Submodule.subset_span hu1)
    have hle : Submodule.span K (Λ : Set V) ≤ Submodule.span K (Λ₁ : Set V) :=
      Submodule.span_le.mpr hmap
    exact hle hv
  exact selfDual_unitary_equivalence hϖ σ hσ_idem hσR hσϖ htr hnm h h_add_r h_smul_r h_symm
    Λ₁ Λ hfg₁ hspan₁ hsd₁ hfg hspan hsd

end UnitaryReturnIsometry

/-! ## Section 2: Heisenberg Vacuum Overlap & Word-Weight Power Embedding (§§34.2.2, 40.2.2) -/

section VacuumOverlapAndWordWeight

/-- Complex Weil-representation vacuum overlap identity (Liu §34.2.2 p. 380, §40.2.2 p. 478):
if `‖Δ‖² = I^d` (`I ≥ 1`), then `Δ * (I^d)⁻¹ = (conj Δ)⁻¹` and its norm equals `(I^d)^(-1/2)`. -/
theorem heisenberg_vacuum_overlap_complex (Δ : ℂ) {I d : ℕ} (_hI : 1 ≤ I)
    (hΔ : ‖Δ‖ ^ 2 = (I : ℝ) ^ d) :
    Δ * (((I : ℝ) ^ d : ℝ) : ℂ)⁻¹ = (starRingEnd ℂ Δ)⁻¹ ∧
      ‖Δ * (((I : ℝ) ^ d : ℝ) : ℂ)⁻¹‖ = ((I : ℝ) ^ d) ^ (-(1 : ℝ) / 2) := by
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (I : ℝ) ^ d := pow_pos hI_pos d
  have hΔ0 : Δ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hΔ
    linarith
  have hconj0 : starRingEnd ℂ Δ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hΔ0
  have hmul : Δ * starRingEnd ℂ Δ = (((I : ℝ) ^ d : ℝ) : ℂ) := by
    calc Δ * starRingEnd ℂ Δ = (Complex.normSq Δ : ℂ) := Complex.mul_conj Δ
      _ = ((‖Δ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
      _ = (((I : ℝ) ^ d : ℝ) : ℂ) := by rw [hΔ]
  have hid : Δ * (((I : ℝ) ^ d : ℝ) : ℂ)⁻¹ = (starRingEnd ℂ Δ)⁻¹ := by
    rw [← hmul]
    field_simp [hΔ0, hconj0]
  have hnorm_conj : ‖starRingEnd ℂ Δ‖ = Real.sqrt ((I : ℝ) ^ d) := by
    rw [Complex.norm_conj]
    have h0 : 0 ≤ ‖Δ‖ := norm_nonneg Δ
    rw [← Real.sqrt_sq h0, hΔ]
  refine ⟨hid, ?_⟩
  rw [hid, norm_inv, hnorm_conj, Real.sqrt_eq_rpow, ← Real.rpow_neg hpow_pos.le, neg_div]

/-- Positive real version of the vacuum overlap coefficient identity. -/
theorem heisenberg_vacuum_overlap_pos_real {Δ : ℝ} (hΔpos : 0 < Δ) {I d : ℕ} (_hI : 1 ≤ I)
    (hΔ : Δ ^ 2 = (I : ℝ) ^ d) :
    Δ * ((I : ℝ) ^ d)⁻¹ = Δ⁻¹ ∧
      Δ * ((I : ℝ) ^ d)⁻¹ = ((I : ℝ) ^ d) ^ (-(1 : ℝ) / 2) := by
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (I : ℝ) ^ d := pow_pos hI_pos d
  have hid : Δ * ((I : ℝ) ^ d)⁻¹ = Δ⁻¹ := by
    rw [← hΔ]
    field_simp [hΔpos.ne']
  have hrpow : Δ⁻¹ = ((I : ℝ) ^ d) ^ (-(1 : ℝ) / 2) := by
    have hsqrt : Δ = Real.sqrt ((I : ℝ) ^ d) := by rw [← hΔ, Real.sqrt_sq hΔpos.le]
    rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_neg hpow_pos.le, neg_div]
  exact ⟨hid, hid.trans hrpow⟩

/-- Word weights commute with natural-number powers (e.g., `d = 2k` in `I(γ)^{-d/2}`). -/
theorem wordWeight_pow {A : Type*} (w : A → ℝ≥0∞) (k n : ℕ)
    (p : LiuFirstArrow.MoveWord A n) :
    LiuFirstArrow.wordWeight (fun a => (w a) ^ k) n p =
      (LiuFirstArrow.wordWeight w n p) ^ k := by
  induction n with
  | zero => simp [LiuFirstArrow.wordWeight]
  | succ n ih =>
    change (w p.1) ^ k * LiuFirstArrow.wordWeight (fun a => (w a) ^ k) n p.2 =
      (w p.1 * LiuFirstArrow.wordWeight w n p.2) ^ k
    rw [ih p.2, mul_pow]

/-- Multiplicative `k`-th power word-reconstruction embedding for arbitrary `LocalMoveSystem`s. -/
theorem lattice_word_reconstruction_power_embedding {L A : Type*}
    (sys : LiuLatticeReconstruction.LocalMoveSystem L A) (k : ℕ) :
    ∃ word : { x : L // x ≠ sys.std } ↪ (Σ n : ℕ, LiuFirstArrow.MoveWord A (n + 1)),
      ∀ x : { x : L // x ≠ sys.std },
        ((sys.index x.1 : ℝ≥0∞)⁻¹) ^ k =
          LiuFirstArrow.wordWeight (fun a => ((sys.placeQ a : ℝ≥0∞)⁻¹) ^ k) _ (word x).2 := by
  obtain ⟨word, hword⟩ := LiuLatticeReconstruction.lattice_word_reconstruction_embedding sys
  refine ⟨word, fun x => ?_⟩
  rw [hword x, wordWeight_pow]

end VacuumOverlapAndWordWeight

/-! ## Section 3: Nongraph Lagrangian Dichotomy & Schrödinger Vanishing (§34.2.2) -/

section NongraphLagrangianVanishing

/-- Doubled Hermitian/bilinear form `h(u₁, v₁) - h(u₂, v₂)` on `W × W` (`W ⊕ (-W)`). -/
def doubledForm {K W : Type*} [Ring K] (h : W → W → K) (p q : W × W) : K :=
  h p.1 q.1 - h p.2 q.2

/-- If a Lagrangian `L ⊂ W ⊕ (-W)` projects injectively to the second factor, then `L` is
the graph of a unitary isometry `δ : W ≃ₗ[K] W`. -/
theorem lagrangian_graph_of_snd_inj {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (h : W → W → K)
    (h_add_l : ∀ u v w, h (u + v) w = h u w + h v w)
    (hnd : ∀ u : W, (∀ v : W, h u v = 0) → u = 0)
    (L : Submodule K (W × W))
    (hiso : ∀ p ∈ L, ∀ q ∈ L, doubledForm h p q = 0)
    (hdim : Module.finrank K L = Module.finrank K W)
    (hinj : Function.Injective ((LinearMap.snd K W W).comp L.subtype)) :
    ∃ δ : W ≃ₗ[K] W, (∀ u v : W, h (δ u) (δ v) = h u v) ∧
      (∀ p : W × W, p ∈ L ↔ p.1 = δ p.2) := by
  let sndL : L →ₗ[K] W := (LinearMap.snd K W W).comp L.subtype
  have hbij : Function.Bijective sndL :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let sndEquiv : L ≃ₗ[K] W := LinearEquiv.ofBijective sndL hbij
  let δlin : W →ₗ[K] W := (LinearMap.fst K W W).comp (L.subtype.comp sndEquiv.symm.toLinearMap)
  have hmem_pair : ∀ u : W, (δlin u, u) ∈ L := by
    intro u
    have hs : sndEquiv (sndEquiv.symm u) = u := sndEquiv.apply_symm_apply u
    have h2 : (sndEquiv.symm u).1.2 = u := hs
    have h1 : (sndEquiv.symm u).1.1 = δlin u := rfl
    have heq : (sndEquiv.symm u).1 = (δlin u, u) := Prod.ext h1 h2
    rw [← heq]
    exact (sndEquiv.symm u).2
  have hiso_δ : ∀ u v : W, h (δlin u) (δlin v) = h u v := by
    intro u v
    have h0 := hiso (δlin u, u) (hmem_pair u) (δlin v, v) (hmem_pair v)
    exact sub_eq_zero.mp h0
  have hzero_l : ∀ w : W, h 0 w = 0 := fun w => by
    have ha : h 0 w = h 0 w + h 0 w := by simpa using h_add_l 0 0 w
    have := congrArg (fun x => x - h 0 w) ha
    simpa using this.symm
  have hδ_inj : Function.Injective δlin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply hnd u
    intro v
    rw [← hiso_δ u v, hu, hzero_l]
  have hδ_bij : Function.Bijective δlin :=
    ⟨hδ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hδ_inj⟩
  let δ : W ≃ₗ[K] W := LinearEquiv.ofBijective δlin hδ_bij
  refine ⟨δ, hiso_δ, ?_⟩
  intro p
  constructor
  · intro hp
    let q : L := ⟨p, hp⟩
    have hq_snd : sndEquiv q = p.2 := rfl
    have hq_eq : sndEquiv.symm p.2 = q := by
      rw [← hq_snd]
      exact sndEquiv.symm_apply_apply q
    have hfst := congrArg (fun x : L => x.1.1) hq_eq
    exact hfst.symm
  · intro hp
    have heq : p = (δ p.2, p.2) := Prod.ext hp rfl
    rw [heq]
    exact hmem_pair p.2

/-- **Doubled-space Lagrangian dichotomy (Liu §34.2.2 pp. 382–383):**
Any maximal isotropic subspace `L ⊂ W ⊕ (-W)` (`finrank L = finrank W`) is either the graph
of a unitary isometry `δ : W ≃ₗ[K] W`, or contains a nonzero vector `(c, 0)` in the first factor. -/
theorem lagrangian_dichotomy {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (h : W → W → K)
    (h_add_l : ∀ u v w, h (u + v) w = h u w + h v w)
    (hnd : ∀ u : W, (∀ v : W, h u v = 0) → u = 0)
    (L : Submodule K (W × W))
    (hiso : ∀ p ∈ L, ∀ q ∈ L, doubledForm h p q = 0)
    (hdim : Module.finrank K L = Module.finrank K W) :
    (∃ δ : W ≃ₗ[K] W, (∀ u v : W, h (δ u) (δ v) = h u v) ∧
      (∀ p : W × W, p ∈ L ↔ p.1 = δ p.2)) ∨
    (∃ c : W, c ≠ 0 ∧ (c, (0 : W)) ∈ L) := by
  by_cases hinj : Function.Injective ((LinearMap.snd K W W).comp L.subtype)
  · exact Or.inl (lagrangian_graph_of_snd_inj h h_add_l hnd L hiso hdim hinj)
  · right
    rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    rcases hinj with ⟨⟨⟨c, d⟩, hmem⟩, hc0, hne⟩
    change d = 0 at hc0
    subst hc0
    have hc_ne : c ≠ 0 := by
      intro hcz
      apply hne
      ext <;> simp [hcz]
    exact ⟨c, hc_ne, hmem⟩

/-- Any functional fixed under multiplication by a nontrivial character vanishes. -/
theorem nongraph_functional_vanishes_of_character_invariance {E S : Type*}
    [AddCommGroup E] [Module ℂ E] (ψ : S → ℂ) (Φ : E)
    (hinv : ∀ s : S, ψ s • Φ = Φ) (hnt : ∃ s₀ : S, ψ s₀ ≠ 1) : Φ = 0 := by
  rcases hnt with ⟨s₀, hs₀⟩
  have hsub : (ψ s₀ - 1) • Φ = 0 := by
    rw [sub_smul, one_smul, hinv s₀, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hs₀)

/-- **Full-rank nongraph Schrödinger trace vanishing (Liu §34.2.2, `ψ_w(tr(ZXc))`):**
If `X *ᵥ c ≠ 0` and `Φ` is invariant under the Heisenberg translation character
`Z ↦ ψ(Z ⬝ᵥ (X *ᵥ c))` for nontrivial `ψ : K → ℂ`, then `Φ = 0`. -/
theorem nongraph_schrodinger_trace_vanishes {K m n E : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n]
    [AddCommGroup E] [Module ℂ E]
    (X : Matrix m n K) (c : n → K) (hXc : X *ᵥ c ≠ 0)
    (ψ : K → ℂ) (hψ : ∃ a : K, ψ a ≠ 1) (Φ : E)
    (hinv : ∀ Z : m → K, ψ (Z ⬝ᵥ (X *ᵥ c)) • Φ = Φ) : Φ = 0 := by
  have hi : ∃ i : m, (X *ᵥ c) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hXc (funext h)
  rcases hi with ⟨i, hi_ne⟩
  rcases hψ with ⟨a, ha⟩
  let Z0 : m → K := Pi.single i (a * ((X *ᵥ c) i)⁻¹)
  have hdot : Z0 ⬝ᵥ (X *ᵥ c) = a := by
    simp only [dotProduct, Z0]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      field_simp [hi_ne]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi_mem
      exact (hi_mem (Finset.mem_univ i)).elim
  have hψ0 : ψ (Z0 ⬝ᵥ (X *ᵥ c)) ≠ 1 := by rwa [hdot]
  exact nongraph_functional_vanishes_of_character_invariance (fun Z : m → K => ψ (Z ⬝ᵥ (X *ᵥ c)))
    Φ hinv ⟨Z0, hψ0⟩

end NongraphLagrangianVanishing

/-! ## Section 4: Archimedean Formal-Degree Positivity & End-to-End First-Arrow Coercivity (§34.2.2, Prop 34.1) -/

section FormalDegreeAndFirstArrowCoercivity

/-- Archimedean discrete-series formal-degree factor positivity (Liu §34.2.2 p. 383):
for an orthogonal projection `p_λ` (`p_λ² = p_λ`, `p_λ* = p_λ`) and `p_λ P ≠ 0` with `d_λ > 0`,
`re ⟪P, p_λ P⟫ = ‖p_λ P‖²` and `0 < d_λ⁻¹ * ‖p_λ P‖²`. -/
theorem formal_degree_projection_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : E →L[ℂ] E) (hidem : ∀ x : E, p (p x) = p x)
    (hselfadj : ∀ x y : E, ⟪p x, y⟫_ℂ = ⟪x, p y⟫_ℂ)
    {d_lam : ℝ} (hd : 0 < d_lam) {P : E} (hpP : p P ≠ 0) :
    RCLike.re ⟪P, p P⟫_ℂ = ‖p P‖ ^ 2 ∧ 0 < d_lam⁻¹ * ‖p P‖ ^ 2 := by
  have hinner : ⟪P, p P⟫_ℂ = ⟪p P, p P⟫_ℂ := by
    calc ⟪P, p P⟫_ℂ = ⟪P, p (p P)⟫_ℂ := by rw [hidem P]
      _ = ⟪p P, p P⟫_ℂ := (hselfadj P (p P)).symm
  have hre : RCLike.re ⟪P, p P⟫_ℂ = ‖p P‖ ^ 2 := by
    rw [hinner]
    simp [← Complex.ofReal_pow]
  have hnorm_pos : 0 < ‖p P‖ := norm_pos_iff.mpr hpP
  exact ⟨hre, by positivity⟩

/-- **End-to-end First-Arrow Coercivity (composing `LocalMoveSystem`, `chosenWord_operator_bound`,
formal-degree positivity, and `LiuWall3.hilbert_doubling_lower_bound_and_injective`):**
From any local lattice reconstruction system whose step budget satisfies `η < 1/3` and a nonzero
Archimedean discrete-series component `p_λ P ≠ 0` (`c := d_λ⁻¹ * ‖p_λ P‖² > 0`), the Gram
identity `‖U y‖² = c * re ⟪y, (I + ∑' x, T x) y⟫` implies absolute norm convergence,
`‖∑' x, T x‖ ≤ η/(1-η) < 1/2`, uniform coercivity `(c/2) * ‖y‖² ≤ ‖U y‖²`, and `Injective U`. -/
theorem end_to_end_first_arrow_coercivity {L A E : Type*}
    (sys : LiuLatticeReconstruction.LocalMoveSystem L A) (k : ℕ)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : { x : L // x ≠ sys.std } → (E →L[ℂ] E))
    (hTerm : ∀ x, (‖T x‖₊ : ℝ≥0∞) ≤ ((sys.index x.1 : ℝ≥0∞)⁻¹) ^ k)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1 / 3)
    (hStep : (∑' a : A, ((sys.placeQ a : ℝ≥0∞)⁻¹) ^ k) ≤ ENNReal.ofReal η)
    (p : E →L[ℂ] E) (hidem : ∀ y : E, p (p y) = p y)
    (hselfadj : ∀ x y : E, ⟪p x, y⟫_ℂ = ⟪x, p y⟫_ℂ)
    {d_lam : ℝ} (hd : 0 < d_lam) {P : E} (hpP : p P ≠ 0)
    (U : E →L[ℂ] E)
    (hgram : ∀ y : E, ‖U y‖ ^ 2 =
      (d_lam⁻¹ * ‖p P‖ ^ 2) * RCLike.re ⟪y, (ContinuousLinearMap.id ℂ E + ∑' x, T x) y⟫_ℂ) :
    Summable T ∧ ‖(∑' x, T x)‖ ≤ η / (1 - η) ∧ η / (1 - η) < 1 / 2 ∧
      0 < d_lam⁻¹ * ‖p P‖ ^ 2 ∧
      (∀ y : E, ((d_lam⁻¹ * ‖p P‖ ^ 2) / 2) * ‖y‖ ^ 2 ≤ ‖U y‖ ^ 2) ∧
      Function.Injective U := by
  obtain ⟨word, hword⟩ := lattice_word_reconstruction_power_embedding.{_, _, 0} sys k
  have hlt1 : η < 1 := lt_trans hη (by norm_num)
  obtain ⟨hsumm, hnorm⟩ := LiuFirstArrow.chosenWord_operator_bound
    (fun a => ((sys.placeQ a : ℝ≥0∞)⁻¹) ^ k) word T
    (fun x => (hTerm x).trans_eq (hword x)) η hη0 hlt1 hStep
  have hcpos : 0 < d_lam⁻¹ * ‖p P‖ ^ 2 :=
    (formal_degree_projection_pos p hidem hselfadj hd hpP).2
  have hhalf : η / (1 - η) < 1 / 2 := by
    have hden : 0 < 1 - η := by linarith
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  let K : E →L[ℂ] E := ContinuousLinearMap.id ℂ E + ∑' x, T x
  have hKdiff : K - ContinuousLinearMap.id ℂ E = ∑' x, T x := add_sub_cancel_left _ _
  have hKbound : ‖K - ContinuousLinearMap.id ℂ E‖ ≤ η / (1 - η) := by
    rw [hKdiff]
    exact hnorm
  have hnorm_le_half : ‖K - ContinuousLinearMap.id ℂ E‖ ≤ 1 / 2 := hKbound.trans hhalf.le
  have hcoerc : ∀ y : E, ((d_lam⁻¹ * ‖p P‖ ^ 2) / 2) * ‖y‖ ^ 2 ≤ ‖U y‖ ^ 2 := by
    intro y
    have hcs : |RCLike.re ⟪y, (K - ContinuousLinearMap.id ℂ E) y⟫_ℂ| ≤
        ‖y‖ * ‖(K - ContinuousLinearMap.id ℂ E) y‖ :=
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm y _)
    have hop : ‖(K - ContinuousLinearMap.id ℂ E) y‖ ≤
        ‖K - ContinuousLinearMap.id ℂ E‖ * ‖y‖ :=
      (K - ContinuousLinearMap.id ℂ E).le_opNorm y
    have herr : |RCLike.re ⟪y, (K - ContinuousLinearMap.id ℂ E) y⟫_ℂ| ≤ (1 / 2) * ‖y‖ ^ 2 := by
      calc |RCLike.re ⟪y, (K - ContinuousLinearMap.id ℂ E) y⟫_ℂ|
          ≤ ‖y‖ * (‖K - ContinuousLinearMap.id ℂ E‖ * ‖y‖) :=
            hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg y))
        _ = ‖K - ContinuousLinearMap.id ℂ E‖ * ‖y‖ ^ 2 := by ring
        _ ≤ (1 / 2) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm_le_half (sq_nonneg _)
    have hsplit : RCLike.re ⟪y, K y⟫_ℂ =
        ‖y‖ ^ 2 + RCLike.re ⟪y, (K - ContinuousLinearMap.id ℂ E) y⟫_ℂ := by
      have hid : K y = y + (K - ContinuousLinearMap.id ℂ E) y := by simp
      rw [hid, inner_add_right, map_add]
      have hself : RCLike.re ⟪y, y⟫_ℂ = ‖y‖ ^ 2 := by simp [← Complex.ofReal_pow]
      linarith
    have hlow : (1 / 2) * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, K y⟫_ℂ := by
      have hneg := (abs_le.mp herr).1
      linarith
    rw [hgram y]
    calc ((d_lam⁻¹ * ‖p P‖ ^ 2) / 2) * ‖y‖ ^ 2
        = (d_lam⁻¹ * ‖p P‖ ^ 2) * ((1 / 2) * ‖y‖ ^ 2) := by ring
      _ ≤ (d_lam⁻¹ * ‖p P‖ ^ 2) * RCLike.re ⟪y, K y⟫_ℂ :=
        mul_le_mul_of_nonneg_left hlow hcpos.le
  have hinj : Function.Injective U := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hle : ((d_lam⁻¹ * ‖p P‖ ^ 2) / 2) * ‖y‖ ^ 2 ≤ 0 := by
      have h := hcoerc y
      rw [hy, norm_zero] at h
      simpa using h
    by_contra hne
    have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hne
    have hc2 : 0 < (d_lam⁻¹ * ‖p P‖ ^ 2) / 2 := by linarith
    have hpos : 0 < ((d_lam⁻¹ * ‖p P‖ ^ 2) / 2) * ‖y‖ ^ 2 := by positivity
    linarith
  exact ⟨hsumm, hnorm, hhalf, hcpos, hcoerc, hinj⟩

end FormalDegreeAndFirstArrowCoercivity

/-! ## Section 5: Newton Identities Trace-to-Determinant Bridge (§34.2.3, `det R_j = det R_j^W`) -/

section NewtonTraceDeterminantBridge

private lemma eval_psum_eq {K σ : Type*} [CommRing K] [Fintype σ] (x : σ → K) (m : ℕ) :
    MvPolynomial.eval x (MvPolynomial.psum σ K m) = ∑ i : σ, (x i) ^ m := by
  simp [MvPolynomial.psum]

/-- **Newton identities equality of elementary symmetric polynomials:**
In characteristic `0`, if `∑ x_i^k = ∑ y_i^k` for all `1 ≤ k ≤ |σ|`, then
`e_k(x) = e_k(y)` for all `k ≤ |σ|`. -/
theorem esymm_eq_of_pow_sum_eq {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (x y : σ → K)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card σ → ∑ i : σ, (x i) ^ k = ∑ i : σ, (y i) ^ k) :
    ∀ k : ℕ, k ≤ Fintype.card σ →
      MvPolynomial.eval x (MvPolynomial.esymm σ K k) =
        MvPolynomial.eval y (MvPolynomial.esymm σ K k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk_le
    cases k with
    | zero => simp
    | succ m =>
      have hkx := congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum σ K (m + 1))
      have hky := congrArg (MvPolynomial.eval y) (MvPolynomial.mul_esymm_eq_sum σ K (m + 1))
      have hsum_eq :
          MvPolynomial.eval x
              (∑ a ∈ Finset.antidiagonal (m + 1) with a.1 < m + 1,
                (-1) ^ a.1 * MvPolynomial.esymm σ K a.1 * MvPolynomial.psum σ K a.2) =
            MvPolynomial.eval y
              (∑ a ∈ Finset.antidiagonal (m + 1) with a.1 < m + 1,
                (-1) ^ a.1 * MvPolynomial.esymm σ K a.1 * MvPolynomial.psum σ K a.2) := by
        simp only [map_sum, map_mul, map_pow, map_neg, map_one]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        have ha1_lt : a.1 < m + 1 := ha.2
        have ha1_le : a.1 ≤ Fintype.card σ := le_trans ha1_lt.le hk_le
        have ha2_ge1 : 1 ≤ a.2 := by omega
        have ha2_le : a.2 ≤ Fintype.card σ := by omega
        have hes := ih a.1 ha1_lt ha1_le
        have hps : MvPolynomial.eval x (MvPolynomial.psum σ K a.2) =
            MvPolynomial.eval y (MvPolynomial.psum σ K a.2) := by
          rw [eval_psum_eq, eval_psum_eq]
          exact hpow a.2 ha2_ge1 ha2_le
        rw [hes, hps]
      have hmul_eq : ((m + 1 : ℕ) : K) * MvPolynomial.eval x (MvPolynomial.esymm σ K (m + 1)) =
          ((m + 1 : ℕ) : K) * MvPolynomial.eval y (MvPolynomial.esymm σ K (m + 1)) := by
        have hx' : ((m + 1 : ℕ) : K) * MvPolynomial.eval x (MvPolynomial.esymm σ K (m + 1)) =
            (-1) ^ (m + 2) * MvPolynomial.eval x
              (∑ a ∈ Finset.antidiagonal (m + 1) with a.1 < m + 1,
                (-1) ^ a.1 * MvPolynomial.esymm σ K a.1 * MvPolynomial.psum σ K a.2) := by
          simpa using hkx
        have hy' : ((m + 1 : ℕ) : K) * MvPolynomial.eval y (MvPolynomial.esymm σ K (m + 1)) =
            (-1) ^ (m + 2) * MvPolynomial.eval y
              (∑ a ∈ Finset.antidiagonal (m + 1) with a.1 < m + 1,
                (-1) ^ a.1 * MvPolynomial.esymm σ K a.1 * MvPolynomial.psum σ K a.2) := by
          simpa using hky
        rw [hx', hy', hsum_eq]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hmul_eq

/-- **Equal eigenvalue power sums force identical monic characteristic polynomials:**
If `∑ x_i^k = ∑ y_i^k` for `1 ≤ k ≤ |σ|` in characteristic `0`, then
`∏ i, (X - C (x i)) = ∏ i, (X - C (y i))`. -/
theorem monic_poly_eq_of_pow_sum_eq {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (x y : σ → K)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card σ → ∑ i : σ, (x i) ^ k = ∑ i : σ, (y i) ^ k) :
    (∏ i : σ, (Polynomial.X - Polynomial.C (x i))) =
      ∏ i : σ, (Polynomial.X - Polynomial.C (y i)) := by
  have hpow_neg : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card σ →
      ∑ i : σ, (-x i) ^ k = ∑ i : σ, (-y i) ^ k := by
    intro k hk1 hk2
    have hpow_neg_gen : ∀ z : σ → K, (∑ i : σ, (-z i) ^ k) = (-1 : K) ^ k * ∑ i : σ, (z i) ^ k :=
      fun z => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [neg_eq_neg_one_mul (z i), mul_pow]
    rw [hpow_neg_gen x, hpow_neg_gen y, hpow k hk1 hk2]
  have hes := esymm_eq_of_pow_sum_eq (fun i => -x i) (fun i => -y i) hpow_neg
  let sx : Multiset K := Finset.univ.val.map fun i : σ => -x i
  let sy : Multiset K := Finset.univ.val.map fun i : σ => -y i
  have hx_card : Multiset.card sx = Fintype.card σ := by simp [sx, Finset.card_univ]
  have hy_card : Multiset.card sy = Fintype.card σ := by simp [sy, Finset.card_univ]
  have hx_sum : (∏ i : σ, (Polynomial.X - Polynomial.C (x i))) =
      ∑ j ∈ Finset.range (Fintype.card σ + 1),
        Polynomial.C (sx.esymm j) * Polynomial.X ^ (Fintype.card σ - j) := by
    have hprod : (∏ i : σ, (Polynomial.X - Polynomial.C (x i))) =
        (sx.map fun t => Polynomial.X + Polynomial.C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_)
      dsimp only [Function.comp_apply]
      rw [sub_eq_add_neg, map_neg]
    rw [hprod, Multiset.prod_X_add_C_eq_sum_esymm sx, hx_card]
  have hy_sum : (∏ i : σ, (Polynomial.X - Polynomial.C (y i))) =
      ∑ j ∈ Finset.range (Fintype.card σ + 1),
        Polynomial.C (sy.esymm j) * Polynomial.X ^ (Fintype.card σ - j) := by
    have hprod : (∏ i : σ, (Polynomial.X - Polynomial.C (y i))) =
        (sy.map fun t => Polynomial.X + Polynomial.C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_)
      dsimp only [Function.comp_apply]
      rw [sub_eq_add_neg, map_neg]
    rw [hprod, Multiset.prod_X_add_C_eq_sum_esymm sy, hy_card]
  rw [hx_sum, hy_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ Fintype.card σ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hx_ev : sx.esymm j = MvPolynomial.eval (fun i => -x i) (MvPolynomial.esymm σ K j) :=
    (MvPolynomial.aeval_esymm_eq_multiset_esymm σ K j (fun i => -x i)).symm
  have hy_ev : sy.esymm j = MvPolynomial.eval (fun i => -y i) (MvPolynomial.esymm σ K j) :=
    (MvPolynomial.aeval_esymm_eq_multiset_esymm σ K j (fun i => -y i)).symm
  rw [hx_ev, hy_ev, hes j hj_le]

/-- **Equal eigenvalue power sums force equal determinants/products (Liu §34.2.3, `det R_j = det R_j^W`):**
If `∑ x_i^k = ∑ y_i^k` for `1 ≤ k ≤ |σ|` in characteristic `0`, then `∏ i, x i = ∏ i, y i`. -/
theorem prod_eq_of_pow_sum_eq {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (x y : σ → K)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card σ → ∑ i : σ, (x i) ^ k = ∑ i : σ, (y i) ^ k) :
    (∏ i : σ, x i) = ∏ i : σ, y i := by
  have hpoly := monic_poly_eq_of_pow_sum_eq x y hpow
  have heval := congrArg (Polynomial.eval (0 : K)) hpoly
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub, Finset.prod_neg] at heval
  have hpow0 : (-1 : K) ^ Fintype.card σ ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hpow0 heval

end NewtonTraceDeterminantBridge

end LiuFirstArrowGramClosure

#print axioms LiuFirstArrowGramClosure.exists_unit_norm_vector_of_selfDual
#print axioms LiuFirstArrowGramClosure.exists_unit_vector_of_selfDual
#print axioms LiuFirstArrowGramClosure.hermitian_integral_orthonormal_basis
#print axioms LiuFirstArrowGramClosure.selfDual_unitary_equivalence
#print axioms LiuFirstArrowGramClosure.kneserNeighbor_unitary_equivalence
#print axioms LiuFirstArrowGramClosure.heisenberg_vacuum_overlap_complex
#print axioms LiuFirstArrowGramClosure.heisenberg_vacuum_overlap_pos_real
#print axioms LiuFirstArrowGramClosure.wordWeight_pow
#print axioms LiuFirstArrowGramClosure.lattice_word_reconstruction_power_embedding
#print axioms LiuFirstArrowGramClosure.lagrangian_graph_of_snd_inj
#print axioms LiuFirstArrowGramClosure.lagrangian_dichotomy
#print axioms LiuFirstArrowGramClosure.nongraph_functional_vanishes_of_character_invariance
#print axioms LiuFirstArrowGramClosure.nongraph_schrodinger_trace_vanishes
#print axioms LiuFirstArrowGramClosure.formal_degree_projection_pos
#print axioms LiuFirstArrowGramClosure.end_to_end_first_arrow_coercivity
#print axioms LiuFirstArrowGramClosure.esymm_eq_of_pow_sum_eq
#print axioms LiuFirstArrowGramClosure.monic_poly_eq_of_pow_sum_eq
#print axioms LiuFirstArrowGramClosure.prod_eq_of_pow_sum_eq
