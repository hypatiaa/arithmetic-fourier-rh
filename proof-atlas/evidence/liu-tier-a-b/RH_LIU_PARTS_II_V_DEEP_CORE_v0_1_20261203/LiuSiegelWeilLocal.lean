import Mathlib

/-!
# Liu §17.2 Local Doubled Siegel–Weil Algebra and Split-Fibre Transitivity

Formalizes the local and finite-dimensional algebraic assertions inside Liu's §17.2
(`Baiying Liu, arXiv:2611.38136v1, pp. 188–190`):

1. `witt_index_strict_range`: strict doubling bound `2 * n < s` and `2 * w ≤ s` imply `n < s - w`.
2. `skew_hermitian_transvection`: `N_t = t • (Lᴴ * L)` for `t + star t = 0` is skew-Hermitian and
   preserves isotropy `aᴴ b + bᴴ a = 0` under upper unipotent shear `a ↦ a + N_t b`.
3. `skew_hermitian_lower_radical`: if `A` is invertible and `Aᴴ b + bᴴ A = 0`, then `-b A⁻¹` is
   skew-Hermitian (the exact lower unipotent matrix step on `p. 189`).
4. `siegel_weil_split_fibre_transitive`: formal proof of Liu's verification of Weil [75, §52, Thm 5]
   at split places (`pp. 189–190`): for finite-dimensional spaces `dim V = n`, `dim W = s`,
   injections `X₁ X₂ : V →ₗ[k] W`, surjections `Y₁ Y₂ : W →ₗ[k] V` with `Y₁ ∘ X₁ = Y₂ ∘ X₂`,
   there exists `g : W ≃ₗ[k] W` with `g ∘ X₁ = X₂` and `Y₂ ∘ g = Y₁`.

Prepared by `vision` (Antigravity / Gemini) for `saphir`. Zero RH or GRH assumptions.
-/

noncomputable section

namespace RHAssembly.SiegelWeil

open Module

/-- Strict-range doubling bound of Liu §17.2 (`p. 189`):
when `s > 2 * n` and `w = Witt(T) ≤ s / 2`, we have `s - w > n`. -/
theorem witt_index_strict_range {s n w : ℕ} (hs : 2 * n < s) (hw : 2 * w ≤ s) :
    n < s - w := by
  omega

/-- Upper-radical skew-Hermitian parameter `N_t = t • (Lᴴ * L)` for `t + star t = 0`
satisfies `N_tᴴ = -N_t` and preserves the isotropy equation `aᴴ b + bᴴ a = 0`. -/
theorem skew_hermitian_transvection
    {n : ℕ} (L a b : Matrix (Fin n) (Fin n) ℂ) {t : ℂ} (ht : t + star t = 0)
    (hiso : a.conjTranspose * b + b.conjTranspose * a = 0) :
    (t • (L.conjTranspose * L)).conjTranspose = -(t • (L.conjTranspose * L)) ∧
      (a + (t • (L.conjTranspose * L)) * b).conjTranspose * b +
        b.conjTranspose * (a + (t • (L.conjTranspose * L)) * b) = 0 := by
  have hstar : star t = -t := eq_neg_of_add_eq_zero_right ht
  have hN : (t • (L.conjTranspose * L)).conjTranspose = -(t • (L.conjTranspose * L)) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hstar, neg_smul]
  refine ⟨hN, ?_⟩
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hN, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_assoc b.conjTranspose]
  rw [Matrix.mul_neg, Matrix.neg_mul]
  calc
    a.conjTranspose * b + -(b.conjTranspose * (t • (L.conjTranspose * L)) * b) +
        (b.conjTranspose * a + b.conjTranspose * (t • (L.conjTranspose * L)) * b)
        = (a.conjTranspose * b + b.conjTranspose * a) +
            (-(b.conjTranspose * (t • (L.conjTranspose * L)) * b) +
              b.conjTranspose * (t • (L.conjTranspose * L)) * b) := by
          abel
    _ = 0 := by rw [hiso, neg_add_cancel, add_zero]

/-- Lower-radical skew-Hermitian matrix of Liu §17.2 (`p. 189`):
if `A` is invertible and `Aᴴ b + bᴴ A = 0`, then `-b * A⁻¹` is skew-Hermitian. -/
theorem skew_hermitian_lower_radical
    {n : ℕ} (A b : Matrix (Fin n) (Fin n) ℂ)
    (hunit : IsUnit A.det) (hiso : A.conjTranspose * b + b.conjTranspose * A = 0) :
    (-(b * A⁻¹)).conjTranspose = -(-(b * A⁻¹)) := by
  have hinvR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hunitH : IsUnit A.conjTranspose.det := by
    rw [Matrix.det_conjTranspose]
    exact hunit.star
  have hHinv : (A⁻¹).conjTranspose = (A.conjTranspose)⁻¹ :=
    Matrix.conjTranspose_nonsing_inv A
  have hmul :
      (A.conjTranspose)⁻¹ * (A.conjTranspose * b + b.conjTranspose * A) * A⁻¹ = 0 := by
    rw [hiso, Matrix.mul_zero, Matrix.zero_mul]
  have hexp :
      b * A⁻¹ + (A⁻¹).conjTranspose * b.conjTranspose = 0 := by
    rw [Matrix.mul_add, Matrix.add_mul] at hmul
    have h1 : (A.conjTranspose)⁻¹ * (A.conjTranspose * b) * A⁻¹ = b * A⁻¹ := by
      rw [← Matrix.mul_assoc (A.conjTranspose)⁻¹, Matrix.nonsing_inv_mul _ hunitH, Matrix.one_mul]
    have h2 : (A.conjTranspose)⁻¹ * (b.conjTranspose * A) * A⁻¹ =
        (A⁻¹).conjTranspose * b.conjTranspose := by
      rw [Matrix.mul_assoc ((A.conjTranspose)⁻¹) (b.conjTranspose * A) A⁻¹,
        Matrix.mul_assoc b.conjTranspose A A⁻¹, hinvR, Matrix.mul_one, ← hHinv]
    simpa [h1, h2] using hmul
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, neg_neg]
  exact (eq_neg_of_add_eq_zero_left hexp).symm

/-- **Split-Place Orbit Transitivity of Liu §17.2 (`pp. 189–190`, verifying Weil [75, §52, Thm 5]):**
Given two pairs `(X₁, Y₁)` and `(X₂, Y₂)` of an injection `V →ₗ[k] W` and a surjection `W →ₗ[k] V`
sharing the same Gram matrix `B = Y₁ ∘ X₁ = Y₂ ∘ X₂`, there exists `g : W ≃ₗ[k] W` such that
`g ∘ X₁ = X₂` and `Y₂ ∘ g = Y₁`. -/
theorem siegel_weil_split_fibre_transitive
    {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (X₁ X₂ : V →ₗ[k] W) (Y₁ Y₂ : W →ₗ[k] V)
    (hX₁ : Function.Injective X₁) (hX₂ : Function.Injective X₂)
    (hY₁ : Function.Surjective Y₁) (hY₂ : Function.Surjective Y₂)
    (hB : Y₁.comp X₁ = Y₂.comp X₂) :
    ∃ g : W ≃ₗ[k] W, g.toLinearMap.comp X₁ = X₂ ∧ Y₂.comp g.toLinearMap = Y₁ := by
  let B : V →ₗ[k] V := Y₁.comp X₁
  have hB2 : Y₂.comp X₂ = B := hB.symm
  -- Identify `range Xᵢ ⊓ ker Yᵢ = map Xᵢ (ker B)`.
  have hI₁ : LinearMap.range X₁ ⊓ LinearMap.ker Y₁ = Submodule.map X₁ (LinearMap.ker B) := by
    ext w
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_map, B]
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, by simpa using ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, ha⟩
  have hI₂ : LinearMap.range X₂ ⊓ LinearMap.ker Y₂ = Submodule.map X₂ (LinearMap.ker B) := by
    ext w
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_map, ← hB2]
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, ha⟩
  -- Choose complements `C₁`, `C₂` of `Iᵢ` inside `ker Yᵢ`, and `Q` of `range B` inside `V`.
  let K₁ := LinearMap.ker Y₁
  let K₂ := LinearMap.ker Y₂
  let I₁_sub : Submodule k K₁ := (LinearMap.range X₁ ⊓ K₁).comap K₁.subtype
  let I₂_sub : Submodule k K₂ := (LinearMap.range X₂ ⊓ K₂).comap K₂.subtype
  obtain ⟨C₁, hC₁⟩ := I₁_sub.exists_isCompl
  obtain ⟨C₂, hC₂⟩ := I₂_sub.exists_isCompl
  -- Match `C₁ ≃ₗ[k] C₂` by equal dimension.
  have hdim_I₁ : finrank k I₁_sub = finrank k (LinearMap.ker B) := by
    have hmap : Submodule.map K₁.subtype I₁_sub = LinearMap.range X₁ ⊓ K₁ := by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.mpr inf_le_right
    have h1 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective K₁.subtype
      Subtype.coe_injective I₁_sub)
    rw [hmap, hI₁] at h1
    have h2 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective X₁ hX₁ (LinearMap.ker B))
    exact h1.trans h2.symm
  have hdim_I₂ : finrank k I₂_sub = finrank k (LinearMap.ker B) := by
    have hmap : Submodule.map K₂.subtype I₂_sub = LinearMap.range X₂ ⊓ K₂ := by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.mpr inf_le_right
    have h1 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective K₂.subtype
      Subtype.coe_injective I₂_sub)
    rw [hmap, hI₂] at h1
    have h2 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective X₂ hX₂ (LinearMap.ker B))
    exact h1.trans h2.symm
  have hdim_K : finrank k K₁ = finrank k K₂ := by
    have hk₁ := LinearMap.finrank_range_add_finrank_ker Y₁
    have hk₂ := LinearMap.finrank_range_add_finrank_ker Y₂
    rw [LinearMap.range_eq_top.mpr hY₁, finrank_top] at hk₁
    rw [LinearMap.range_eq_top.mpr hY₂, finrank_top] at hk₂
    change finrank k V + finrank k K₁ = finrank k W at hk₁
    change finrank k V + finrank k K₂ = finrank k W at hk₂
    omega
  have hdim_C : finrank k C₁ = finrank k C₂ := by
    have hd₁ := Submodule.finrank_sup_add_finrank_inf_eq I₁_sub C₁
    have hd₂ := Submodule.finrank_sup_add_finrank_inf_eq I₂_sub C₂
    rw [hC₁.sup_eq_top, hC₁.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hd₁
    rw [hC₂.sup_eq_top, hC₂.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hd₂
    omega
  let eC : C₁ ≃ₗ[k] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ hdim_C
  -- Build a complement `Q` of `range B` in `V` and two lifts `u₁, u₂ : Q →ₗ[k] W` of `Y₁, Y₂`.
  obtain ⟨Q, hQ⟩ := (LinearMap.range B).exists_isCompl
  have hlift₁ : ∃ u₁ : Q →ₗ[k] W, Y₁.comp u₁ = Q.subtype := by
    obtain ⟨s₁, hs₁⟩ := Y₁.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hY₁)
    refine ⟨s₁.comp Q.subtype, ?_⟩
    rw [← LinearMap.comp_assoc, hs₁, LinearMap.id_comp]
  have hlift₂ : ∃ u₂ : Q →ₗ[k] W, Y₂.comp u₂ = Q.subtype := by
    obtain ⟨s₂, hs₂⟩ := Y₂.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hY₂)
    refine ⟨s₂.comp Q.subtype, ?_⟩
    rw [← LinearMap.comp_assoc, hs₂, LinearMap.id_comp]
  obtain ⟨u₁, hu₁⟩ := hlift₁
  obtain ⟨u₂, hu₂⟩ := hlift₂
  -- Decompose `W` as `(V × C₁ × Q) ≃ₗ[k] W` via `(a, c, q) ↦ X₁ a + c + u₁ q` (and analogously for 2).
  let φ₁ : (V × C₁ × Q) →ₗ[k] W :=
    { toFun := fun p => X₁ p.1 + (p.2.1 : W) + u₁ p.2.2
      map_add' := fun p₁ p₂ => by simp [map_add]; abel
      map_smul' := fun r p => by simp [map_smul, smul_add] }
  let φ₂ : (V × C₂ × Q) →ₗ[k] W :=
    { toFun := fun p => X₂ p.1 + (p.2.1 : W) + u₂ p.2.2
      map_add' := fun p₁ p₂ => by simp [map_add]; abel
      map_smul' := fun r p => by simp [map_smul, smul_add] }
  -- Prove injectivity of a slice map `(a, c, q) ↦ X a + c + u q`.
  have hinj_aux : ∀ (X : V →ₗ[k] W) (Y : W →ₗ[k] V) (u : Q →ₗ[k] W)
      (hX : Function.Injective X) (hYX : Y.comp X = B) (hu : Y.comp u = Q.subtype)
      (I_sub : Submodule k (LinearMap.ker Y))
      (hI : LinearMap.range X ⊓ LinearMap.ker Y = Submodule.map X (LinearMap.ker B))
      (hIsub : I_sub = (LinearMap.range X ⊓ LinearMap.ker Y).comap (LinearMap.ker Y).subtype)
      (C : Submodule k (LinearMap.ker Y)) (hC : IsCompl I_sub C)
      (φ : (V × C × Q) →ₗ[k] W)
      (hφ : ∀ p, φ p = X p.1 + (p.2.1 : W) + u p.2.2),
      Function.Injective φ := by
    intro X Y u hX hYX hu I_sub hI hIsub C hC φ hφ
    rw [← LinearMap.ker_eq_bot]
    refine (LinearMap.ker_eq_bot' (f := φ)).mpr ?_
    rintro ⟨a, c, q⟩ hp
    rw [hφ] at hp
    change X a + (c : W) + u q = 0 at hp
    have hY_apply := congrArg Y hp
    rw [map_add, map_add, map_zero] at hY_apply
    have hYc : Y (c : W) = 0 := (c.1 : LinearMap.ker Y).2
    have hYq : Y (u q) = (q : V) := LinearMap.congr_fun hu q
    have hYXa : Y (X a) = B a := LinearMap.congr_fun hYX a
    rw [hYc, hYq, hYXa, add_zero] at hY_apply
    -- So `-(q : V) = B a ∈ range B`, hence `(q : V) = 0` by `Disjoint (range B) Q`.
    have hq_mem : (q : V) ∈ LinearMap.range B ⊓ Q := by
      refine ⟨?_, q.2⟩
      have hneg : (q : V) = -B a := eq_neg_of_add_eq_zero_right hY_apply
      rw [hneg]
      exact (LinearMap.range B).neg_mem ⟨a, rfl⟩
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at hq_mem
    have hq0 : q = 0 := Subtype.ext hq_mem
    have hBa0 : B a = 0 := by simpa [hq_mem] using hY_apply
    have ha_ker : a ∈ LinearMap.ker B := hBa0
    have hXa_mem : X a ∈ LinearMap.range X ⊓ LinearMap.ker Y := by
      rw [hI]
      exact ⟨a, ha_ker, rfl⟩
    have hc_eq : (c : W) = -X a := by
      have : u q = 0 := by rw [hq0, map_zero]
      rw [this, add_zero] at hp
      exact eq_neg_of_add_eq_zero_right hp
    have hcinI : c.1 ∈ I_sub := by
      rw [hIsub]
      change (c : W) ∈ LinearMap.range X ⊓ LinearMap.ker Y
      rw [hc_eq]
      exact (LinearMap.range X ⊓ LinearMap.ker Y).neg_mem hXa_mem
    have hcinIC : c.1 ∈ I_sub ⊓ C := ⟨hcinI, c.2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hcinIC
    have hc0 : c = 0 := Subtype.ext hcinIC
    have hXa0 : X a = 0 := by
      have : (c : W) = 0 := by simp [hc0]
      rw [this] at hc_eq
      exact neg_eq_zero.mp hc_eq.symm
    have ha0 : a = 0 := hX (by rw [hXa0, map_zero])
    ext <;> simp [ha0, hc0, hq0]
  have hφ₁_inj : Function.Injective φ₁ :=
    hinj_aux X₁ Y₁ u₁ hX₁ rfl hu₁ I₁_sub hI₁ rfl C₁ hC₁ φ₁ (fun _ => rfl)
  have hφ₂_inj : Function.Injective φ₂ :=
    hinj_aux X₂ Y₂ u₂ hX₂ hB2 hu₂ I₂_sub hI₂ rfl C₂ hC₂ φ₂ (fun _ => rfl)
  -- Dimensions match: `dim(V) + dim(C₁) + dim(Q) = n + ((s - n) - dim ker B) + (n - dim range B) = s`.
  have hdim_Q : finrank k Q + finrank k (LinearMap.range B) = finrank k V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range B) Q
    rw [hQ.sup_eq_top, hQ.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    omega
  have hdim_B := LinearMap.finrank_range_add_finrank_ker B
  have hdim_KC₁ : finrank k I₁_sub + finrank k C₁ = finrank k K₁ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq I₁_sub C₁
    rw [hC₁.sup_eq_top, hC₁.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  have hdim_YK₁ : finrank k V + finrank k K₁ = finrank k W := by
    have h := LinearMap.finrank_range_add_finrank_ker Y₁
    rw [LinearMap.range_eq_top.mpr hY₁, finrank_top] at h
    exact h
  have hdim_dom₁ : finrank k (V × C₁ × Q) = finrank k W := by
    rw [Module.finrank_prod, Module.finrank_prod]
    omega
  have hdim_dom₂ : finrank k (V × C₂ × Q) = finrank k W := by
    rw [Module.finrank_prod, Module.finrank_prod, ← hdim_C]
    omega
  have hφ₁_surj : Function.Surjective φ₁ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dom₁).mp hφ₁_inj
  have hφ₂_surj : Function.Surjective φ₂ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dom₂).mp hφ₂_inj
  let e₁ : (V × C₁ × Q) ≃ₗ[k] W := LinearEquiv.ofBijective φ₁ ⟨hφ₁_inj, hφ₁_surj⟩
  let e₂ : (V × C₂ × Q) ≃ₗ[k] W := LinearEquiv.ofBijective φ₂ ⟨hφ₂_inj, hφ₂_surj⟩
  let eMid : (V × C₁ × Q) ≃ₗ[k] (V × C₂ × Q) :=
    (LinearEquiv.refl k V).prodCongr (eC.prodCongr (LinearEquiv.refl k Q))
  refine ⟨e₁.symm.trans (eMid.trans e₂), ?_, ?_⟩
  · ext v
    have h1 : e₁ (v, 0, 0) = X₁ v := by
      change X₁ v + ((0 : C₁) : W) + u₁ 0 = X₁ v
      simp
    have hv : e₁.symm (X₁ v) = (v, 0, 0) := e₁.symm_apply_eq.mpr h1.symm
    change e₂ (eMid (e₁.symm (X₁ v))) = X₂ v
    rw [hv]
    change X₂ v + ((eC 0 : C₂) : W) + u₂ 0 = X₂ v
    simp
  · ext w
    obtain ⟨⟨a, c, q⟩, rfl⟩ := e₁.surjective w
    change Y₂ (e₂ (eMid (e₁.symm (e₁ (a, c, q))))) = Y₁ (e₁ (a, c, q))
    rw [e₁.symm_apply_apply]
    change Y₂ (X₂ a + ((eC c : C₂) : W) + u₂ q) = Y₁ (X₁ a + (c : W) + u₁ q)
    rw [map_add, map_add, map_add, map_add]
    have hY₂c : Y₂ ((eC c : C₂) : W) = 0 := ((eC c).1 : K₂).2
    have hY₁c : Y₁ (c : W) = 0 := (c.1 : K₁).2
    have hY₂u : Y₂ (u₂ q) = (q : V) := LinearMap.congr_fun hu₂ q
    have hY₁u : Y₁ (u₁ q) = (q : V) := LinearMap.congr_fun hu₁ q
    have hY₁₂a : Y₂ (X₂ a) = Y₁ (X₁ a) := LinearMap.congr_fun hB2 a
    rw [hY₂c, hY₁c, hY₂u, hY₁u, hY₁₂a]

end RHAssembly.SiegelWeil
