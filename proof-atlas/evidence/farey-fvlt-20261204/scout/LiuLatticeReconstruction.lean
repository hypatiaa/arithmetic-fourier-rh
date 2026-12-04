import LiuFirstArrowWordBound
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Liu Split and Self-Dual Lattice Reconstruction (arXiv:2611.38136v1 §§34.2.2, 40.2.3)

Formalized in Lean 4.35.0 with zero `sorry`, zero `RH`/`GRH` assumptions, and standard axioms only:
1. Shared DVR intersection-index drop: `q * relIdx M₁ L' = relIdx M L'`.
2. Split-pair dual intersection invariance, exact `splitIndex` drop by `q` (on both `w`
   and `w̄`), commensurable step existence, and split neighbor move bound
   `≤ (q^r - 1) / (q - 1)` per side (`≤ 2 * ((q^r - 1) / (q - 1))` total).
3. Nonsplit unramified self-dual Hermitian Kneser neighbor construction:
   `Λ₁ = Λ₀ ⊔ span R {x}` (`Λ₀ = {z ∈ Λ | h x z ∈ R}`) is integral and **self-dual**
   (`hermDual h Λ₁ = Λ₁`), preserves `L' ⊓ Λ = L' ⊓ Λ₀`, drops `relIdx Λ L'` by
   exact factor `q` (including residue characteristic 2), exists for any commensurable
   self-dual `L' ≠ Λ`, and has cardinality `≤ q₀ * ((q_w^r - 1) / (q_w - 1))`.
4. Multi-place strong-induction word-reversal reconstruction embedding into
   `LiuFirstArrow.MoveWord`, exact product-index factorization, composition with
   `LiuFirstArrow.chosenWord_operator_bound`, and explicit arithmetic budget bounds
   (`18 * [E : ℚ] < 2 ^ (2 * r) → η < 1 / 3` so `η / (1 - η) < 1 / 2`).
-/

open scoped ENNReal Pointwise

namespace LiuLatticeReconstruction

/-! ## Section 0: Shared DVR Lattice Index-Drop Infrastructure -/

section DVRIndex

lemma subring_smul_eq {K : Type*} [Field K] {R : Subring K} {V : Type*} [AddCommGroup V]
    [Module K V] [Module R V] [IsScalarTower R K V] (r : R) (v : V) :
    r • v = (r : K) • v :=
  (algebraMap_smul K r v).symm

/-- Relative index `[L' : L' ∩ M]`, matching Liu's intersection index `[L' : L' ∩ Λ]`. -/
noncomputable def relIdx {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (M L' : Submodule R V) : ℕ :=
  (L' ⊓ M).toAddSubgroup.relIndex L'.toAddSubgroup

lemma relIdx_self {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (L' : Submodule R V) : relIdx L' L' = 1 := by
  simp [relIdx]

lemma relIdx_eq_one_iff {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {M L' : Submodule R V} : relIdx M L' = 1 ↔ L' ≤ M := by
  simp only [relIdx, AddSubgroup.relIndex_eq_one]
  exact ⟨fun h v hv => (h hv).2, fun h v hv => ⟨hv, h hv⟩⟩

lemma relIdx_eq_of_inf_eq {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {M₁ M₂ L' : Submodule R V} (h : L' ⊓ M₁ = L' ⊓ M₂) :
    relIdx M₁ L' = relIdx M₂ L' := by
  simp [relIdx, h]

lemma submodule_toAddSubgroup_sup {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (A B : Submodule R V) :
    (A ⊔ B).toAddSubgroup = A.toAddSubgroup ⊔ B.toAddSubgroup := by
  ext v
  simp only [Submodule.mem_toAddSubgroup, Submodule.mem_sup, AddSubgroup.mem_sup]

lemma uniformizer_ne_zero_in_K {K : Type*} [Field K] {R : Subring K} {ϖ : R}
    (hϖ : Irreducible ϖ) : (ϖ : K) ≠ 0 := by
  intro h
  exact hϖ.ne_zero (ZeroMemClass.coe_eq_zero.mp h)

lemma ideal_span_uniformizer_isMaximal {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) :
    (Ideal.span {ϖ} : Ideal R).IsMaximal := by
  have h : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  rw [← h]
  exact IsLocalRing.maximalIdeal.isMaximal R

lemma ideal_smul_mem_eq_span_uniformizer {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup V] [Module R V]
    {ϖ : R} (hϖ : Irreducible ϖ) {M : Submodule R V} {x : V}
    (hx : x ∉ M) (hϖx : ϖ • x ∈ M) :
    {a : R | a • x ∈ M} = (Ideal.span {ϖ} : Ideal R) := by
  let I : Ideal R :=
    { carrier := {a : R | a • x ∈ M}
      zero_mem' := by simp [zero_smul]
      add_mem' := fun ha hb => by
        show (_ + _) • x ∈ M
        rw [add_smul]
        exact M.add_mem ha hb
      smul_mem' := fun c {a} ha => by
        show (c * a) • x ∈ M
        rw [mul_smul]
        exact M.smul_mem c ha }
  have hle : Ideal.span {ϖ} ≤ I := by
    rw [Ideal.span_le]
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact hϖx
  have hne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    change (1 : R) • x ∈ M at h1
    rw [one_smul] at h1
    exact hx h1
  have hmax : (Ideal.span {ϖ} : Ideal R).IsMaximal := ideal_span_uniformizer_isMaximal hϖ
  have heq : Ideal.span {ϖ} = I := hmax.eq_of_le hne hle
  exact congrArg SetLike.coe heq.symm

lemma card_quotient_span_uniformizer {R : Type*} [CommRing R] (ϖ : R) :
    (Ideal.span {ϖ} : Ideal R).toAddSubgroup.index = Nat.card (R ⧸ Ideal.span {ϖ}) := by
  let mkq : R →+ (R ⧸ Ideal.span {ϖ}) := (Ideal.Quotient.mk (Ideal.span {ϖ})).toAddMonoidHom
  have hker : mkq.ker = (Ideal.span {ϖ} : Ideal R).toAddSubgroup := by
    ext a
    simp [mkq, Ideal.Quotient.eq_zero_iff_mem]
  have hrange : mkq.range = ⊤ :=
    AddMonoidHom.range_eq_top.mpr Ideal.Quotient.mk_surjective
  rw [← hker, AddSubgroup.index_ker, hrange]
  exact Nat.card_congr (Equiv.Set.univ (R ⧸ Ideal.span {ϖ}))

/-- Primitively enlarging `M` by `x ∉ M` with `ϖ • x ∈ M` gives subgroup index `q`. -/
lemma enlarge_relIndex_eq_q {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup V] [Module R V]
    {ϖ : R} (hϖ : Irreducible ϖ) (M : Submodule R V) {x : V}
    (hx : x ∉ M) (hϖx : ϖ • x ∈ M) :
    M.toAddSubgroup.relIndex (M ⊔ Submodule.span R {x}).toAddSubgroup =
      Nat.card (R ⧸ Ideal.span {ϖ}) := by
  rw [submodule_toAddSubgroup_sup, sup_comm, AddSubgroup.relIndex_sup_right]
  let f : R →+ V :=
    { toFun := fun a => a • x
      map_zero' := zero_smul R x
      map_add' := fun a b => add_smul a b x }
  have hmap : (⊤ : AddSubgroup R).map f = (Submodule.span R {x}).toAddSubgroup := by
    ext v
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have hcomap : M.toAddSubgroup.comap f = (Ideal.span {ϖ} : Ideal R).toAddSubgroup := by
    ext a
    have heq := ideal_smul_mem_eq_span_uniformizer hϖ hx hϖx
    have ha : a ∈ {a : R | a • x ∈ M} ↔ a ∈ (Ideal.span {ϖ} : Ideal R) := by
      rw [heq]; rfl
    simpa [AddSubgroup.mem_comap, f] using ha
  rw [← hmap, ← AddSubgroup.relIndex_comap, hcomap, AddSubgroup.relIndex_top_right]
  exact card_quotient_span_uniformizer ϖ

/-- **Core intersection-index drop theorem:**
For any `L', M : Submodule R V` and primitive enlargement vector `x ∈ L'`, `x ∉ M`, `ϖ • x ∈ M`,
`M₁ = M ⊔ span R {x}` satisfies `q * relIdx M₁ L' = relIdx M L'`. -/
theorem intersection_enlarge_drop {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup V] [Module R V]
    {ϖ : R} (hϖ : Irreducible ϖ) (L' M : Submodule R V) {x : V}
    (hxL : x ∈ L') (hxM : x ∉ M) (hϖx : ϖ • x ∈ M) :
    Nat.card (R ⧸ Ideal.span {ϖ}) * relIdx (M ⊔ Submodule.span R {x}) L' = relIdx M L' := by
  let M₁ := M ⊔ Submodule.span R {x}
  have hspan_le : Submodule.span R {x} ≤ L' := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL)
  have hmod : L' ⊓ M₁ = (L' ⊓ M) ⊔ Submodule.span R {x} := by
    change L' ⊓ (M ⊔ Submodule.span R {x}) = (L' ⊓ M) ⊔ Submodule.span R {x}
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le M hspan_le, inf_comm, sup_comm]
  have hstep : (L' ⊓ M).toAddSubgroup.relIndex (L' ⊓ M₁).toAddSubgroup =
      Nat.card (R ⧸ Ideal.span {ϖ}) := by
    rw [hmod]
    exact enlarge_relIndex_eq_q hϖ (L' ⊓ M) (fun h => hxM h.2) ⟨L'.smul_mem ϖ hxL, hϖx⟩
  have hle1 : (L' ⊓ M).toAddSubgroup ≤ (L' ⊓ M₁).toAddSubgroup := fun v hv =>
    ⟨hv.1, Submodule.mem_sup_left hv.2⟩
  have hle2 : (L' ⊓ M₁).toAddSubgroup ≤ L'.toAddSubgroup := fun _ hv => hv.1
  have hmul := @AddSubgroup.relIndex_mul_relIndex _ _ _ _ _ hle1 hle2
  rw [hstep] at hmul
  exact hmul

/-- Commensurable step extraction: if `L' ≰ M` and every element of `L'` is killed into `M`
by a power of `ϖ`, there exists `x ∈ L' \ M` with `ϖ • x ∈ M`. -/
lemma exists_primitive_step {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ϖ : R) {L' M : Submodule R V} (hnot : ¬(L' ≤ M))
    (hcomm : ∀ u ∈ L', ∃ k : ℕ, (ϖ ^ k) • u ∈ M) :
    ∃ x ∈ L', x ∉ M ∧ ϖ • x ∈ M := by
  classical
  rcases Set.not_subset.mp hnot with ⟨u, huL, huM⟩
  have hex : ∃ k : ℕ, (ϖ ^ k) • u ∈ M := hcomm u huL
  let k0 := Nat.find hex
  have hk0 : (ϖ ^ k0) • u ∈ M := Nat.find_spec hex
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hzero : k0 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, pow_zero, one_smul] at hk0
    exact huM hk0
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0_pos.ne'
  refine ⟨(ϖ ^ k) • u, L'.smul_mem _ huL, Nat.find_min hex (by omega), ?_⟩
  rw [hk, pow_succ', mul_smul] at hk0
  exact hk0

/-- **Shared DVR functional lemma (works in all characteristics for both bilinear and Hermitian forms):**
Let `σ : K ≃+* K` satisfy `σ(σ c) = c`, `σ(R) ⊆ R`, and `σ(ϖ) = ϖ`. Let `F : V → V → K` be
`K`-linear in the second variable and `σ`-semilinear in the first.
If `orthDual σ F Λ = M` (`Λ₀ = {z ∈ Λ | F x z ∈ R}`) with `x ∉ M` and `ϖ • x ∈ M`, then
any `u` pairing integrally with `Λ₀` lies in `M ⊔ span R {x}`. -/
lemma sesq_dual_sub_eq_sup {K : Type*} [Field K] {R : Subring K} [IsDiscreteValuationRing R]
    {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    {ϖ : R} (hϖ : Irreducible ϖ)
    (σ : K ≃+* K) (hσ_idem : ∀ c : K, σ (σ c) = c)
    (hσR : ∀ c ∈ R, σ c ∈ R) (hσϖ : σ (ϖ : K) = (ϖ : K))
    (F : V → V → K)
    (hF_add_r : ∀ u v w, F u (v + w) = F u v + F u w)
    (hF_smul_r : ∀ (c : K) u v, F u (c • v) = c * F u v)
    (hF_sub_l : ∀ u v w, F (u - v) w = F u w - F v w)
    (hF_smul_l : ∀ (c : K) u v, F (c • u) v = σ c * F u v)
    {Λ M : Submodule R V} (hΛM : ∀ u : V, (∀ z ∈ Λ, F u z ∈ R) ↔ u ∈ M)
    {x : V} (hxM : x ∉ M) (hϖx : ϖ • x ∈ M)
    {u : V} (hu : ∀ z ∈ Λ, F x z ∈ R → F u z ∈ R) :
    u ∈ M ⊔ Submodule.span R {x} := by
  have hϖK : (ϖ : K) ≠ 0 := uniformizer_ne_zero_in_K hϖ
  have hmax : (Ideal.span {ϖ} : Ideal R).IsMaximal := ideal_span_uniformizer_isMaximal hϖ
  let : Field (R ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field (Ideal.span {ϖ})
  let k := R ⧸ Ideal.span {ϖ}
  let mkR : R →+* k := Ideal.Quotient.mk (Ideal.span {ϖ})
  have hϖ_mem : ∀ z ∈ Λ, (ϖ : K) * F x z ∈ R := by
    intro z hz
    have hx_pair : F (ϖ • x) z ∈ R := (hΛM (ϖ • x)).mpr hϖx z hz
    rw [subring_smul_eq, hF_smul_l, hσϖ] at hx_pair
    exact hx_pair
  have hϖ_uz : ∀ z ∈ Λ, (ϖ : K) * F u z ∈ R := by
    intro z hz
    have hzx : F x (ϖ • z) ∈ R := by
      rw [subring_smul_eq, hF_smul_r]
      exact hϖ_mem z hz
    have hzu : F u (ϖ • z) ∈ R := hu (ϖ • z) (Λ.smul_mem ϖ hz) hzx
    rw [subring_smul_eq, hF_smul_r] at hzu
    exact hzu
  let ψ : Λ → R := fun z => ⟨(ϖ : K) * F x z.1, hϖ_mem z.1 z.2⟩
  let θ : Λ → R := fun z => ⟨(ϖ : K) * F u z.1, hϖ_uz z.1 z.2⟩
  have hψ_smul : ∀ (a : R) (z : Λ), ψ (a • z) = a * ψ z := by
    intro a z
    ext
    change (ϖ : K) * F x (a • z.1) = (a : K) * ((ϖ : K) * F x z.1)
    rw [subring_smul_eq, hF_smul_r]
    ring
  have hψ_ne : ∃ z₁ : Λ, mkR (ψ z₁) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hxM
    apply (hΛM x).mp
    intro z hz
    have hz0 := hnone ⟨z, hz⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz0
    rcases hz0 with ⟨t, ht⟩
    have hval : (ϖ : K) * F x z = (ϖ : K) * (t : K) := by
      have := congrArg (fun r : R => (r : K)) ht
      simpa [ψ] using this
    have hfx : F x z = (t : K) := mul_left_cancel₀ hϖK hval
    rw [hfx]
    exact t.2
  rcases hψ_ne with ⟨z₁, hz₁_ne⟩
  obtain ⟨r₁, hr₁⟩ := Ideal.Quotient.mk_surjective (mkR (ψ z₁))⁻¹
  let z₀ : Λ := r₁ • z₁
  have hz₀_one : mkR (ψ z₀) = 1 := by
    change mkR (ψ (r₁ • z₁)) = 1
    rw [hψ_smul, map_mul, hr₁]
    exact inv_mul_cancel₀ hz₁_ne
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (mkR (θ z₀))
  let b : R := ⟨σ c.1, hσR c.1 c.2⟩
  have hσb : σ (b : K) = (c : K) := hσ_idem c.1
  have huv_mem : u - b • x ∈ M := by
    apply (hΛM (u - b • x)).mp
    intro z hz
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (mkR (ψ ⟨z, hz⟩))
    let w : V := z - a • z₀.1
    have hwΛ : w ∈ Λ := Λ.sub_mem hz (Λ.smul_mem a z₀.2)
    have hψw : mkR (ψ ⟨w, hwΛ⟩) = 0 := by
      have hsub : ψ ⟨w, hwΛ⟩ = ψ ⟨z, hz⟩ - a * ψ z₀ := by
        ext
        show (ϖ : K) * F x (z - a • z₀.1) = (ϖ : K) * F x z - (a : K) * ((ϖ : K) * F x z₀.1)
        have hsub_r : F x (z - a • z₀.1) = F x z - (a : K) * F x z₀.1 := by
          rw [sub_eq_add_neg, subring_smul_eq a z₀.1, hF_add_r, ← neg_smul, hF_smul_r]
          ring
        rw [hsub_r]
        ring
      rw [hsub, map_sub, map_mul, hz₀_one, mul_one, ha, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hψw
    rcases hψw with ⟨tw, htw⟩
    have hfxw : F x w ∈ R := by
      have hval : (ϖ : K) * F x w = (ϖ : K) * (tw : K) := by
        have := congrArg (fun r : R => (r : K)) htw
        simpa [ψ] using this
      rw [mul_left_cancel₀ hϖK hval]
      exact tw.2
    have hfuw : F u w ∈ R := hu w hwΛ hfxw
    have hvw_rem : F (u - b • x) w ∈ R := by
      rw [subring_smul_eq b x, hF_sub_l, hF_smul_l, hσb]
      exact sub_mem hfuw (mul_mem c.2 hfxw)
    have hmem_z₀ : (ϖ : K) * F (u - b • x) z₀.1 ∈ R := by
      rw [subring_smul_eq b x, hF_sub_l, hF_smul_l, hσb, mul_sub]
      exact sub_mem (hϖ_uz z₀.1 z₀.2)
        (by rw [mul_left_comm]; exact mul_mem c.2 (hϖ_mem z₀.1 z₀.2))
    have hθv_z₀ : mkR ⟨(ϖ : K) * F (u - b • x) z₀.1, hmem_z₀⟩ = 0 := by
      have heq : (⟨(ϖ : K) * F (u - b • x) z₀.1, hmem_z₀⟩ : R) = θ z₀ - c * ψ z₀ := by
        ext
        show (ϖ : K) * F (u - b • x) z₀.1 =
          (ϖ : K) * F u z₀.1 - (c : K) * ((ϖ : K) * F x z₀.1)
        rw [subring_smul_eq b x, hF_sub_l, hF_smul_l, hσb]
        ring
      rw [heq, map_sub, map_mul, hz₀_one, mul_one, hc, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hθv_z₀
    rcases hθv_z₀ with ⟨tz₀, htz₀⟩
    have hvz₀ : F (u - b • x) z₀.1 ∈ R := by
      have hval : (ϖ : K) * F (u - b • x) z₀.1 = (ϖ : K) * (tz₀ : K) := by
        have := congrArg (fun r : R => (r : K)) htz₀
        simpa using this
      rw [mul_left_cancel₀ hϖK hval]
      exact tz₀.2
    have hdecomp : z = w + a • z₀.1 := by simp [w]
    rw [hdecomp, hF_add_r, subring_smul_eq a z₀.1, hF_smul_r]
    exact add_mem hvw_rem (mul_mem a.2 hvz₀)
  have hu_eq : u = (u - b • x) + b • x := by simp
  rw [hu_eq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left huv_mem)
    (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_singleton x))))

end DVRIndex

/-! ## Standalone Finite 1D Subspace Counting Lemma -/

section SubspaceCount

private lemma card_subtype_ne_zero {α : Type*} [Finite α] [Zero α] :
    Nat.card { x : α // x ≠ 0 } = Nat.card α - 1 := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let e : Option { x : α // x ≠ 0 } ≃ α :=
    { toFun := fun o => o.elim 0 Subtype.val
      invFun := fun a => if h : a = 0 then none else some ⟨a, h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some x => simp [x.2]
      right_inv := fun a => by
        by_cases h : a = 0 <;> simp [h] }
  have hopt : Fintype.card { x : α // x ≠ 0 } + 1 = Fintype.card α := by
    rw [← Fintype.card_option, Fintype.card_congr e]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- Counting 1D `k`-subspaces in a finite `k`-vector space `W` of size `q^r`:
`#(1D subspaces) ≤ (q^r - 1) / (q - 1)`. -/
theorem card_1d_subspaces_le {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    [Finite k] [Finite W] {q r : ℕ} (hq : Nat.card k = q) (hW : Nat.card W = q ^ r)
    (hq2 : 2 ≤ q) :
    Nat.card { L : Submodule k W // Module.finrank k L = 1 } ≤ (q ^ r - 1) / (q - 1) := by
  classical
  let L1 := { L : Submodule k W // Module.finrank k L = 1 }
  let Phi : (Σ L : L1, { v : L.1 // (v : W) ≠ 0 }) → { w : W // w ≠ 0 } :=
    fun p => ⟨p.2.1.1, p.2.2⟩
  have hPhi : Function.Injective Phi := by
    rintro ⟨⟨L₁, hL₁⟩, ⟨⟨v₁, hv₁L⟩, hv₁⟩⟩ ⟨⟨L₂, hL₂⟩, ⟨⟨v₂, hv₂L⟩, hv₂⟩⟩ heq
    have hv_eq : v₁ = v₂ := congrArg Subtype.val heq
    subst hv_eq
    have span_eq_of_mem : ∀ {L : Submodule k W} (hL : Module.finrank k L = 1)
        (hvL : v₁ ∈ L), Submodule.span k {v₁} = L := by
      intro L hL hvL
      obtain ⟨v₀, _, hgen⟩ := finrank_eq_one_iff'.mp hL
      obtain ⟨c, hc⟩ := hgen ⟨v₁, hvL⟩
      have hc0 : c ≠ 0 := by
        intro hc0
        apply hv₁
        have hv_eq0 : (⟨v₁, hvL⟩ : L) = 0 := by rw [← hc, hc0, zero_smul]
        exact congrArg Subtype.val hv_eq0
      have hv₀_in_span : v₀.1 ∈ Submodule.span k {v₁} := by
        have hvc : c⁻¹ • v₁ = v₀.1 := by
          have hcv : c • v₀.1 = v₁ := congrArg Subtype.val hc
          calc c⁻¹ • v₁ = c⁻¹ • (c • v₀.1) := by rw [hcv]
            _ = (c⁻¹ * c) • v₀.1 := by rw [smul_smul]
            _ = v₀.1 := by rw [inv_mul_cancel₀ hc0, one_smul]
        rw [← hvc]
        exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (Set.mem_singleton v₁))
      apply le_antisymm
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)
      · intro w hw
        obtain ⟨a, ha⟩ := hgen ⟨w, hw⟩
        have haw : a • v₀.1 = w := congrArg Subtype.val ha
        rw [← haw]
        exact Submodule.smul_mem _ a hv₀_in_span
    have hL_eq : L₁ = L₂ := (span_eq_of_mem hL₁ hv₁L).symm.trans (span_eq_of_mem hL₂ hv₂L)
    subst hL_eq
    rfl
  have hle_card := Nat.card_le_card_of_injective Phi hPhi
  have hfiber : ∀ L : L1, Nat.card { v : L.1 // (v : W) ≠ 0 } = q - 1 := by
    intro ⟨L, hL⟩
    have hLcard : Nat.card L = q := by
      let b : Module.Basis (Fin 1) k L := Module.finBasisOfFinrankEq k L hL
      let : Fintype L := Fintype.ofFinite L
      let : Fintype k := Fintype.ofFinite k
      have heq : L ≃ (Fin 1 → k) := b.equivFun.toEquiv
      have hfin : Fintype.card L = Fintype.card k := by
        rw [Fintype.card_congr heq, Fintype.card_fun, Fintype.card_fin, pow_one]
      rw [Nat.card_eq_fintype_card, hfin, ← Nat.card_eq_fintype_card, hq]
    have hnz : Nat.card { v : L // (v : W) ≠ 0 } = Nat.card { v : L // v ≠ 0 } :=
      Nat.card_congr (Equiv.subtypeEquivRight fun v =>
        ⟨fun h hv => h (congrArg Subtype.val hv), fun h hv => h (Subtype.ext hv)⟩)
    rw [hnz, card_subtype_ne_zero, hLcard]
  have hLHS : Nat.card (Σ L : L1, { v : L.1 // (v : W) ≠ 0 }) = Nat.card L1 * (q - 1) := by
    let : Fintype L1 := Fintype.ofFinite L1
    rw [Nat.card_sigma]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hRHS : Nat.card { w : W // w ≠ 0 } = q ^ r - 1 := by
    rw [card_subtype_ne_zero, hW]
  rw [hLHS, hRHS] at hle_card
  exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num) hq2))).mpr hle_card

end SubspaceCount

/-! ## Section 1: Actual Split-Pair Lattices & Neighbor Counts (Liu p. 381) -/

section SplitPair

variable {K : Type*} [Field K] {R : Subring K}
variable {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- Right dual lattice `{u : V | ∀ z ∈ M, B z u ∈ R}` for a `K`-bilinear pairing `B`. -/
def dualRight (B : V →ₗ[K] V →ₗ[K] K) (M : Submodule R V) : Submodule R V where
  carrier := {u : V | ∀ z ∈ M, B z u ∈ R}
  zero_mem' := fun z _ => by simp [zero_mem]
  add_mem' := fun {u₁ u₂} h₁ h₂ z hz => by
    simpa [map_add] using add_mem (h₁ z hz) (h₂ z hz)
  smul_mem' := fun c {u} hu z hz => by
    show B z (c • u) ∈ R
    rw [subring_smul_eq c u, map_smul, smul_eq_mul]
    exact mul_mem c.2 (hu z hz)

/-- Left dual lattice `{z : V | ∀ u ∈ M, B z u ∈ R}` for a `K`-bilinear pairing `B`. -/
def dualLeft (B : V →ₗ[K] V →ₗ[K] K) (M : Submodule R V) : Submodule R V :=
  dualRight B.flip M

lemma dualRight_antitone (B : V →ₗ[K] V →ₗ[K] K) {M₁ M₂ : Submodule R V}
    (h : M₁ ≤ M₂) : dualRight B M₂ ≤ dualRight B M₁ :=
  fun _ hu z hz => hu z (h hz)

lemma dualLeft_antitone (B : V →ₗ[K] V →ₗ[K] K) {M₁ M₂ : Submodule R V}
    (h : M₁ ≤ M₂) : dualLeft B M₂ ≤ dualLeft B M₁ :=
  dualRight_antitone B.flip h

/-- Split-pair index `[L' : L' ∩ Λ] * [L'^\vee : L'^\vee ∩ Λ^\vee]` (Liu p. 381). -/
noncomputable def splitIndex (B : V →ₗ[K] V →ₗ[K] K) (L' Λ : Submodule R V) : ℕ :=
  relIdx Λ L' * relIdx (dualRight B Λ) (dualRight B L')

/-- **Opposite-side dual intersection invariance (Liu p. 381):**
When `x ∈ L'`, enlarging `Λ` to `Λ₁ = Λ ⊔ span R {x}` keeps `L'^\vee ∩ Λ₁^\vee = L'^\vee ∩ Λ^\vee`. -/
theorem split_dual_intersection_eq (B : V →ₗ[K] V →ₗ[K] K)
    {L' Λ : Submodule R V} {x : V} (hxL : x ∈ L') :
    dualRight B L' ⊓ dualRight B (Λ ⊔ Submodule.span R {x}) =
      dualRight B L' ⊓ dualRight B Λ := by
  apply le_antisymm
  · exact inf_le_inf_left _ (dualRight_antitone B le_sup_left)
  · rintro u ⟨huL, huΛ⟩
    refine ⟨huL, ?_⟩
    intro z hz
    rw [Submodule.mem_sup] at hz
    rcases hz with ⟨w, hw, y, hy, rfl⟩
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨a, rfl⟩
    have h1 : B w u ∈ R := huΛ w hw
    have h2 : B x u ∈ R := huL x hxL
    show B (w + a • x) u ∈ R
    rw [map_add, LinearMap.add_apply, subring_smul_eq a x, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    exact add_mem h1 (mul_mem a.2 h2)

/-- **Exact split-pair index drop (`w` side):**
`q * splitIndex B L' (Λ ⊔ span R {x}) = splitIndex B L' Λ`. -/
theorem split_pair_index_drop [IsDiscreteValuationRing R]
    (B : V →ₗ[K] V →ₗ[K] K) {ϖ : R} (hϖ : Irreducible ϖ)
    (L' Λ : Submodule R V) {x : V} (hxL : x ∈ L') (hxΛ : x ∉ Λ) (hϖx : ϖ • x ∈ Λ) :
    Nat.card (R ⧸ Ideal.span {ϖ}) * splitIndex B L' (Λ ⊔ Submodule.span R {x}) =
      splitIndex B L' Λ := by
  let Λ₁ := Λ ⊔ Submodule.span R {x}
  have h1 : Nat.card (R ⧸ Ideal.span {ϖ}) * relIdx Λ₁ L' = relIdx Λ L' :=
    intersection_enlarge_drop hϖ L' Λ hxL hxΛ hϖx
  have h2 : relIdx (dualRight B Λ₁) (dualRight B L') =
      relIdx (dualRight B Λ) (dualRight B L') :=
    relIdx_eq_of_inf_eq (split_dual_intersection_eq B hxL)
  unfold splitIndex
  rw [h2, ← mul_assoc, h1]

/-- Reflexive biduality after a dual enlargement:
`dualRight B (dualLeft B (M ⊔ span R {x})) = M ⊔ span R {x}` whenever `dualLeft B M = Λ`. -/
theorem dual_enlarge_bidual_eq [IsDiscreteValuationRing R]
    (B : V →ₗ[K] V →ₗ[K] K) {ϖ : R} (hϖ : Irreducible ϖ)
    {Λ : Submodule R V} (hΛ : dualLeft B (dualRight B Λ) = Λ)
    {x : V} (hxM : x ∉ dualRight B Λ) (hϖx : ϖ • x ∈ dualRight B Λ) :
    dualRight B (dualLeft B (dualRight B Λ ⊔ Submodule.span R {x})) =
      dualRight B Λ ⊔ Submodule.span R {x} := by
  let M := dualRight B Λ
  apply le_antisymm
  · intro u hu
    apply sesq_dual_sub_eq_sup hϖ (RingEquiv.refl K) (fun _ => rfl) (fun _ h => h) rfl
      (fun p q => B q p)
      (fun a b c => by rw [map_add, LinearMap.add_apply])
      (fun c a b => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun a b c => by rw [map_sub])
      (fun c a b => by rw [RingEquiv.refl_apply, map_smul, smul_eq_mul])
      (fun v => Iff.rfl)
      hxM hϖx
    intro z hzΛ hxz
    apply hu z
    intro y hy
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨m, hm, s, hs, rfl⟩
    rw [Submodule.mem_span_singleton] at hs
    rcases hs with ⟨a, rfl⟩
    have hzM : z ∈ dualLeft B M := hΛ.symm ▸ hzΛ
    have hm_pair : B z m ∈ R := hzM m hm
    show B.flip (m + a • x) z ∈ R
    change B z (m + a • x) ∈ R
    rw [map_add, subring_smul_eq a x, map_smul, smul_eq_mul]
    exact add_mem hm_pair (mul_mem a.2 hxz)
  · intro u hu z hz
    exact hz u hu

/-- **Opposite-side split-pair index drop (`w̄` side):**
If `x ∈ L'^\vee \ Λ^\vee` with `ϖ • x ∈ Λ^\vee`, setting `Λ_new := dualLeft B (Λ^\vee ⊔ span R {x})`
preserves `L' ⊓ Λ_new = L' ⊓ Λ`, restores `dualRight B Λ_new = Λ^\vee ⊔ span R {x}`, and drops
`splitIndex B L' Λ` by exact factor `q`. -/
theorem split_pair_index_drop_dual [IsDiscreteValuationRing R]
    (B : V →ₗ[K] V →ₗ[K] K) {ϖ : R} (hϖ : Irreducible ϖ)
    (L' Λ : Submodule R V)
    (hL_refl : dualLeft B (dualRight B L') = L')
    (hΛ_refl : dualLeft B (dualRight B Λ) = Λ)
    {x : V} (hxLd : x ∈ dualRight B L') (hxΛd : x ∉ dualRight B Λ)
    (hϖx : ϖ • x ∈ dualRight B Λ) :
    let Λ_new := dualLeft B (dualRight B Λ ⊔ Submodule.span R {x})
    Nat.card (R ⧸ Ideal.span {ϖ}) * splitIndex B L' Λ_new = splitIndex B L' Λ := by
  intro Λ_new
  have hdual := dual_enlarge_bidual_eq B hϖ hΛ_refl hxΛd hϖx
  have hopp : L' ⊓ Λ_new = L' ⊓ Λ := by
    rw [← hL_refl, ← hΛ_refl]
    change dualLeft B (dualRight B L') ⊓ dualLeft B (dualRight B Λ ⊔ Submodule.span R {x}) =
      dualLeft B (dualRight B L') ⊓ dualLeft B (dualRight B Λ)
    exact split_dual_intersection_eq B.flip hxLd
  have h1 : relIdx Λ_new L' = relIdx Λ L' := relIdx_eq_of_inf_eq hopp
  have h2 : relIdx (dualRight B Λ_new) (dualRight B L') =
      relIdx (dualRight B Λ ⊔ Submodule.span R {x}) (dualRight B L') := by
    simp [relIdx, Λ_new, hdual]
  have hdrop : Nat.card (R ⧸ Ideal.span {ϖ}) *
      relIdx (dualRight B Λ ⊔ Submodule.span R {x}) (dualRight B L') =
      relIdx (dualRight B Λ) (dualRight B L') :=
    intersection_enlarge_drop hϖ (dualRight B L') (dualRight B Λ) hxLd hxΛd hϖx
  unfold splitIndex
  rw [h1, h2]
  calc
    Nat.card (R ⧸ Ideal.span {ϖ}) *
        (relIdx Λ L' * relIdx (dualRight B Λ ⊔ Submodule.span R {x}) (dualRight B L'))
        = relIdx Λ L' * (Nat.card (R ⧸ Ideal.span {ϖ}) *
            relIdx (dualRight B Λ ⊔ Submodule.span R {x}) (dualRight B L')) := by ring
    _ = relIdx Λ L' * relIdx (dualRight B Λ) (dualRight B L') := by rw [hdrop]

/-- Commensurable split step existence: whenever `L' ≠ Λ` are reflexive commensurable lattices,
either `w` or `w̄` admits a primitive enlargement dropping `splitIndex B L' Λ` by factor `q`. -/
theorem split_pair_exists_step [IsDiscreteValuationRing R]
    (B : V →ₗ[K] V →ₗ[K] K) {ϖ : R} (hϖ : Irreducible ϖ)
    (L' Λ : Submodule R V) (hne : L' ≠ Λ)
    (hL_refl : dualLeft B (dualRight B L') = L')
    (hΛ_refl : dualLeft B (dualRight B Λ) = Λ)
    (hcomm₁ : ∀ u ∈ L', ∃ k : ℕ, (ϖ ^ k) • u ∈ Λ)
    (hcomm₂ : ∀ u ∈ dualRight B L', ∃ k : ℕ, (ϖ ^ k) • u ∈ dualRight B Λ) :
    ∃ Λ_next : Submodule R V,
      Nat.card (R ⧸ Ideal.span {ϖ}) * splitIndex B L' Λ_next = splitIndex B L' Λ := by
  by_cases hle : L' ≤ Λ
  · have hnotd : ¬(dualRight B L' ≤ dualRight B Λ) := by
      intro hd
      have hΛL : Λ ≤ L' := by
        rw [← hΛ_refl, ← hL_refl]
        exact dualLeft_antitone B hd
      exact hne (le_antisymm hle hΛL)
    rcases exists_primitive_step ϖ hnotd hcomm₂ with ⟨x, hxLd, hxΛd, hϖx⟩
    exact ⟨dualLeft B (dualRight B Λ ⊔ Submodule.span R {x}),
      split_pair_index_drop_dual B hϖ L' Λ hL_refl hΛ_refl hxLd hxΛd hϖx⟩
  · rcases exists_primitive_step ϖ hle hcomm₁ with ⟨x, hxL, hxΛ, hϖx⟩
    exact ⟨Λ ⊔ Submodule.span R {x},
      split_pair_index_drop B hϖ L' Λ hxL hxΛ hϖx⟩

lemma mem_span_singleton_smul_top_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ϖ : R) (y : M) :
    y ∈ (Ideal.span {ϖ} : Ideal R) • (⊤ : Submodule R M) ↔ ∃ m : M, y = ϖ • m := by
  let P : Submodule R M :=
    { carrier := { z : M | ∃ m : M, z = ϖ • m }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
        exact ⟨m₁ + m₂, by simp [smul_add]⟩
      smul_mem' := by
        rintro c _ ⟨m, rfl⟩
        exact ⟨c • m, by rw [← mul_smul c ϖ m, mul_comm c ϖ, mul_smul ϖ c m]⟩ }
  have hle : (Ideal.span {ϖ} : Ideal R) • (⊤ : Submodule R M) ≤ P := by
    rw [Submodule.smul_le]
    intro a ha m _
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    exact ⟨c • m, mul_smul ϖ c m⟩
  have hge : P ≤ (Ideal.span {ϖ} : Ideal R) • (⊤ : Submodule R M) := by
    rintro _ ⟨m, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton ϖ)) trivial
  have heq : (Ideal.span {ϖ} : Ideal R) • (⊤ : Submodule R M) = P := le_antisymm hle hge
  rw [heq]
  rfl

/-- Enlargements `Λ ⊔ span R {x}` (`x ∉ Λ`, `ϖ • x ∈ Λ`) inject into 1D `k`-lines of `Λ ⧸ (ϖ • Λ)`. -/
theorem split_enlargements_le [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ)
    (Λ : Submodule R V) {q r : ℕ} (hq : Nat.card (R ⧸ Ideal.span {ϖ}) = q) (hq2 : 2 ≤ q)
    (hΛW : Nat.card (Λ ⧸ ((Ideal.span {ϖ}) • (⊤ : Submodule R Λ))) = q ^ r) :
    Nat.card { L₁ : Submodule R V // ∃ x : V, x ∉ Λ ∧ ϖ • x ∈ Λ ∧ L₁ = Λ ⊔ Submodule.span R {x} } ≤
      (q ^ r - 1) / (q - 1) := by
  classical
  have hmax : (Ideal.span {ϖ} : Ideal R).IsMaximal := ideal_span_uniformizer_isMaximal hϖ
  let : Field (R ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field (Ideal.span {ϖ})
  let k := R ⧸ Ideal.span {ϖ}
  let I : Ideal R := Ideal.span {ϖ}
  let J : Submodule R Λ := I • (⊤ : Submodule R Λ)
  let W := Λ ⧸ J
  have hann : ∀ (a : R) (m : Λ), a ∈ I → a • m ∈ J :=
    fun a m ha => Submodule.smul_mem_smul ha trivial
  let smulKW : SMul k W := ⟨fun c w =>
    Quotient.liftOn₂ c w (fun a m => J.mkQ (a • m)) (fun a₁ m₁ a₂ m₂ ha hm => by
      have haI : a₁ - a₂ ∈ I := (Submodule.quotientRel_def I).mp ha
      have hmJ : m₁ - m₂ ∈ J := (Submodule.quotientRel_def J).mp hm
      apply (Submodule.Quotient.eq J).mpr
      have hdiff : a₁ • m₁ - a₂ • m₂ = (a₁ - a₂) • m₁ + a₂ • (m₁ - m₂) := by
        ext
        simp only [Submodule.coe_sub, Submodule.coe_add, SetLike.val_smul, sub_smul, smul_sub]
        abel
      rw [hdiff]
      exact J.add_mem (hann _ _ haI) (J.smul_mem a₂ hmJ))⟩
  let : Module k W :=
    { smul := smulKW.smul
      one_smul := fun w => Quotient.inductionOn' w (fun m => congrArg J.mkQ (one_smul R m))
      mul_smul := fun c₁ c₂ w => Quotient.inductionOn₃ c₁ c₂ w (fun a b m =>
        congrArg J.mkQ (mul_smul a b m))
      smul_zero := fun c => Quotient.inductionOn' c (fun a => congrArg J.mkQ (smul_zero a))
      smul_add := fun c w₁ w₂ => Quotient.inductionOn₃ c w₁ w₂ (fun a m₁ m₂ =>
        congrArg J.mkQ (smul_add a m₁ m₂))
      add_smul := fun c₁ c₂ w => Quotient.inductionOn₃ c₁ c₂ w (fun a b m =>
        congrArg J.mkQ (add_smul a b m))
      zero_smul := fun w => Quotient.inductionOn' w (fun m => congrArg J.mkQ (zero_smul R m)) }
  have hϖK : (ϖ : K) ≠ 0 := uniformizer_ne_zero_in_K hϖ
  have span1_finrank : ∀ w : W, w ≠ 0 → Module.finrank k (Submodule.span k {w}) = 1 := by
    intro w hw
    rw [finrank_eq_one_iff']
    refine ⟨⟨w, Submodule.subset_span (Set.mem_singleton w)⟩, ?_, ?_⟩
    · intro h0
      exact hw (congrArg Subtype.val h0)
    · rintro ⟨z, hz⟩
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
  let toLine :
      { L₁ : Submodule R V // ∃ x : V, x ∉ Λ ∧ ϖ • x ∈ Λ ∧ L₁ = Λ ⊔ Submodule.span R {x} } →
      { L : Submodule k W // Module.finrank k L = 1 } := fun ⟨_, hex⟩ =>
    let x := Classical.choose hex
    let hspec := Classical.choose_spec hex
    let w : W := J.mkQ ⟨ϖ • x, hspec.2.1⟩
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hmem : (⟨ϖ • x, hspec.2.1⟩ : Λ) ∈ J := by
        rw [← J.ker_mkQ]
        exact hw0
      rw [mem_span_singleton_smul_top_iff] at hmem
      rcases hmem with ⟨m, hm⟩
      have hval : ϖ • x = ϖ • m.1 := congrArg Subtype.val hm
      rw [subring_smul_eq ϖ x, subring_smul_eq ϖ m.1] at hval
      have hxm : x = m.1 := smul_right_injective V hϖK hval
      have hx_in : x ∈ Λ := by rw [hxm]; exact m.2
      exact hspec.1 hx_in
    ⟨Submodule.span k {w}, span1_finrank w hw_ne⟩
  have hinj : Function.Injective toLine := by
    rintro ⟨L₁, hex₁⟩ ⟨L₂, hex₂⟩ heq
    have hL_eq := congrArg Subtype.val heq
    dsimp only [toLine] at hL_eq
    let x₁ := Classical.choose hex₁
    let h₁ := Classical.choose_spec hex₁
    let x₂ := Classical.choose hex₂
    let h₂ := Classical.choose_spec hex₂
    have step_mem : ∀ {xa xb : V} (hxa : xa ∉ Λ) (hϖxa : ϖ • xa ∈ Λ)
        (hxb : xb ∉ Λ) (hϖxb : ϖ • xb ∈ Λ)
        (hL : Submodule.span k {J.mkQ ⟨ϖ • xb, hϖxb⟩} =
          Submodule.span k {J.mkQ ⟨ϖ • xa, hϖxa⟩}),
        xb ∈ Λ ⊔ Submodule.span R {xa} := by
      intro xa xb _hxa hϖxa _hxb hϖxb hL
      have hwb : J.mkQ ⟨ϖ • xb, hϖxb⟩ ∈ Submodule.span k {J.mkQ ⟨ϖ • xa, hϖxa⟩} := by
        rw [← hL]
        exact Submodule.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_span_singleton] at hwb
      rcases hwb with ⟨c, hc⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hsmul_mk : (Ideal.Quotient.mk I a) • J.mkQ ⟨ϖ • xa, hϖxa⟩ =
          J.mkQ (a • ⟨ϖ • xa, hϖxa⟩) := rfl
      have hdiff : (⟨ϖ • xb - a • (ϖ • xa), Λ.sub_mem hϖxb (Λ.smul_mem a hϖxa)⟩ : Λ) ∈ J := by
        rw [← J.ker_mkQ]
        change J.mkQ (⟨ϖ • xb, hϖxb⟩ - a • ⟨ϖ • xa, hϖxa⟩) = 0
        rw [map_sub, ← hsmul_mk, hc, sub_self]
      rw [mem_span_singleton_smul_top_iff] at hdiff
      rcases hdiff with ⟨m, hm⟩
      have hval : ϖ • xb - a • (ϖ • xa) = ϖ • m.1 := congrArg Subtype.val hm
      have hvalK : (ϖ : K) • (xb - (a : K) • xa - m.1) = 0 := by
        rw [subring_smul_eq ϖ xb, subring_smul_eq a (ϖ • xa),
          subring_smul_eq ϖ xa, subring_smul_eq ϖ m.1] at hval
        rw [smul_sub, smul_sub, smul_comm (ϖ : K) (a : K) xa, hval, sub_self]
      have hzero : xb - (a : K) • xa - m.1 = 0 := (smul_eq_zero.mp hvalK).resolve_left hϖK
      have hxb_eq : xb = m.1 + a • xa := by
        rw [sub_eq_zero, sub_eq_iff_eq_add] at hzero
        rw [subring_smul_eq a xa, hzero]
      rw [hxb_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left m.2)
        (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton xa))))
    have hx₂_in_L₁ : x₂ ∈ L₁ := by
      rw [h₁.2.2]
      exact step_mem h₁.1 h₁.2.1 h₂.1 h₂.2.1 hL_eq.symm
    have hx₁_in_L₂ : x₁ ∈ L₂ := by
      rw [h₂.2.2]
      exact step_mem h₂.1 h₂.2.1 h₁.1 h₁.2.1 hL_eq
    have h12 : L₁ ≤ L₂ := by
      rw [h₁.2.2, sup_le_iff]
      exact ⟨h₂.2.2 ▸ le_sup_left, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₁_in_L₂)⟩
    have h21 : L₂ ≤ L₁ := by
      rw [h₂.2.2, sup_le_iff]
      exact ⟨h₁.2.2 ▸ le_sup_left, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₂_in_L₁)⟩
    exact Subtype.ext (le_antisymm h12 h21)
  have hfin_k : Finite k := Nat.finite_of_card_ne_zero (by rw [hq]; omega)
  have hfin_W : Finite W := Nat.finite_of_card_ne_zero (by
    rw [hΛW]
    exact pow_ne_zero r (by omega))
  exact (Nat.card_le_card_of_injective toLine hinj).trans (card_1d_subspaces_le hq hΛW hq2)

end SplitPair

/-! ## Section 2: Nonsplit Unramified Self-Dual Hermitian Kneser Neighbors (Liu pp. 381, 479) -/

section SelfDualHermitian

variable {K : Type*} [Field K] {R : Subring K}
variable {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- Hermitian dual `{w : V | ∀ z ∈ M, h w z ∈ R}` where `h` is linear in the 2nd variable. -/
def hermDual (σ : K ≃+* K) (hσR : ∀ c ∈ R, σ c ∈ R)
    (h : V → V → K) (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (h_symm : ∀ u v, h v u = σ (h u v))
    (M : Submodule R V) : Submodule R V where
  carrier := {w : V | ∀ z ∈ M, h w z ∈ R}
  zero_mem' := fun z _ => by
    have : h 0 z = σ (h z 0) := h_symm z 0
    have hz0 : h z 0 = 0 := by simpa [zero_smul] using h_smul_r 0 z 0
    rw [this, hz0, map_zero]
    exact zero_mem R
  add_mem' := fun {u₁ u₂} h₁ h₂ z hz => by
    have : h (u₁ + u₂) z = σ (h z (u₁ + u₂)) := h_symm z (u₁ + u₂)
    rw [this, h_add_r, map_add, ← h_symm z u₁, ← h_symm z u₂]
    exact add_mem (h₁ z hz) (h₂ z hz)
  smul_mem' := fun c {u} hu z hz => by
    have : h (c • u) z = σ (h z (c • u)) := h_symm z (c • u)
    rw [this, subring_smul_eq c u, h_smul_r, map_mul, ← h_symm z u]
    exact mul_mem (hσR c.1 c.2) (hu z hz)

lemma hermDual_antitone {σ hσR h h_add h_smul h_symm} {M₁ M₂ : Submodule R V}
    (hle : M₁ ≤ M₂) :
    hermDual σ hσR h h_add h_smul h_symm M₂ ≤ hermDual σ hσR h h_add h_smul h_symm M₁ :=
  fun _ hu z hz => hu z (hle hz)

/-- Kneser core sublattice `Λ₀ := {z ∈ Λ | h x z ∈ R}`. -/
def kneserCore {h : V → V → K}
    (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (Λ : Submodule R V) (x : V) : Submodule R V where
  carrier := {z ∈ Λ | h x z ∈ R}
  zero_mem' := ⟨Λ.zero_mem, by
    have hz0 : h x 0 = 0 := by simpa [zero_smul] using h_smul_r 0 x 0
    rw [hz0]
    exact zero_mem R⟩
  add_mem' := fun {a b} ha hb => ⟨Λ.add_mem ha.1 hb.1, by rw [h_add_r]; exact add_mem ha.2 hb.2⟩
  smul_mem' := fun c {a} ha => ⟨Λ.smul_mem c ha.1, by
    show h x (c • a) ∈ R
    rw [subring_smul_eq c a, h_smul_r]
    exact mul_mem c.2 ha.2⟩

/-- Kneser neighbor `Λ₁ := Λ₀ ⊔ span R {x}`. -/
def kneserNeighbor {h : V → V → K}
    (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (Λ : Submodule R V) (x : V) : Submodule R V :=
  kneserCore h_add_r h_smul_r Λ x ⊔ Submodule.span R {x}

/-- **Kneser neighbor integrality and exact self-duality (Liu pp. 381 & 479, all residue characteristics including 2):**
If `Λ` is self-dual (`hermDual Λ = Λ`), `x ∉ Λ`, `ϖ • x ∈ Λ`, and `h x x ∈ R`, then
`Λ₁ = kneserNeighbor Λ x` is integral AND **self-dual** (`hermDual Λ₁ = Λ₁`). -/
theorem kneserNeighbor_selfDual [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ)
    (σ : K ≃+* K) (hσ_idem : ∀ c : K, σ (σ c) = c)
    (hσR : ∀ c ∈ R, σ c ∈ R) (hσϖ : σ (ϖ : K) = (ϖ : K))
    (h : V → V → K) (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (h_symm : ∀ u v, h v u = σ (h u v))
    {Λ : Submodule R V}
    (hΛ_sd : hermDual σ hσR h h_add_r h_smul_r h_symm Λ = Λ)
    {x : V} (hxΛ : x ∉ Λ) (hϖx : ϖ • x ∈ Λ) (hxx : h x x ∈ R) :
    hermDual σ hσR h h_add_r h_smul_r h_symm (kneserNeighbor h_add_r h_smul_r Λ x) =
      kneserNeighbor h_add_r h_smul_r Λ x := by
  have h_sub_l : ∀ u v w, h (u - v) w = h u w - h v w := by
    intro u v w
    rw [h_symm w (u - v), sub_eq_add_neg, h_add_r]
    have hneg : h w (-v) = -h w v := by simpa using h_smul_r (-1) w v
    rw [hneg, ← sub_eq_add_neg, map_sub, ← h_symm w u, ← h_symm w v]
  have h_smul_l : ∀ (c : K) u v, h (c • u) v = σ c * h u v := by
    intro c u v
    rw [h_symm v (c • u), h_smul_r, map_mul, ← h_symm v u]
  apply le_antisymm
  · intro u hu
    have hu_sup : u ∈ Λ ⊔ Submodule.span R {x} := by
      apply sesq_dual_sub_eq_sup hϖ σ hσ_idem hσR hσϖ h h_add_r h_smul_r h_sub_l h_smul_l
        (fun v => by
          show v ∈ hermDual σ hσR h h_add_r h_smul_r h_symm Λ ↔ v ∈ Λ
          rw [hΛ_sd])
        hxΛ hϖx
      intro z hzΛ hxz
      exact hu z (Submodule.mem_sup_left ⟨hzΛ, hxz⟩)
    rw [Submodule.mem_sup] at hu_sup
    rcases hu_sup with ⟨w, hwΛ, s, hs, rfl⟩
    rw [Submodule.mem_span_singleton] at hs
    rcases hs with ⟨b, rfl⟩
    have hux : h (w + b • x) x ∈ R :=
      hu x (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
    have hbx : h (b • x) x ∈ R := by
      rw [subring_smul_eq b x, h_smul_l]
      exact mul_mem (hσR b.1 b.2) hxx
    have hwx : h w x ∈ R := by
      have : h w x = h (w + b • x) x - h (b • x) x := by
        have := h_symm x (w + b • x)
        rw [this, h_add_r, map_add, ← h_symm x w, ← h_symm x (b • x)]
        ring
      rw [this]
      exact sub_mem hux hbx
    have hxw : h x w ∈ R := by
      rw [h_symm]
      exact hσR _ hwx
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hwΛ, hxw⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_singleton x))))
  · intro u hu z hz
    change u ∈ kneserCore h_add_r h_smul_r Λ x ⊔ Submodule.span R {x} at hu
    change z ∈ kneserCore h_add_r h_smul_r Λ x ⊔ Submodule.span R {x} at hz
    rw [Submodule.mem_sup] at hu hz
    rcases hu with ⟨u₀, hu₀, su, hsu, rfl⟩
    rcases hz with ⟨z₀, hz₀, sz, hsz, rfl⟩
    rw [Submodule.mem_span_singleton] at hsu hsz
    rcases hsu with ⟨a, rfl⟩
    rcases hsz with ⟨b, rfl⟩
    have hadd_l : ∀ p q r, h (p + q) r = h p r + h q r := by
      intro p q r
      rw [h_symm r (p + q), h_add_r, map_add, ← h_symm r p, ← h_symm r q]
    have heq : h (u₀ + a • x) (z₀ + b • x) =
        h u₀ z₀ + (b : K) * h u₀ x + σ (a : K) * h x z₀ + σ (a : K) * (b : K) * h x x := by
      calc h (u₀ + a • x) (z₀ + b • x)
          = h u₀ (z₀ + b • x) + h (a • x) (z₀ + b • x) := hadd_l _ _ _
        _ = (h u₀ z₀ + h u₀ (b • x)) + (h (a • x) z₀ + h (a • x) (b • x)) := by
            rw [h_add_r u₀, h_add_r (a • x)]
        _ = h u₀ z₀ + (b : K) * h u₀ x + σ (a : K) * h x z₀ + σ (a : K) * (b : K) * h x x := by
            rw [subring_smul_eq a x, subring_smul_eq b x,
              h_smul_r (b : K) u₀ x, h_smul_l (a : K) x z₀,
              h_smul_r (b : K) ((a : K) • x) x, h_smul_l (a : K) x x]
            ring
    rw [heq]
    have h1 : h u₀ z₀ ∈ R := by
      have hu_mem : u₀ ∈ hermDual σ hσR h h_add_r h_smul_r h_symm Λ := hΛ_sd.symm ▸ hu₀.1
      exact hu_mem z₀ hz₀.1
    have h2 : h u₀ x ∈ R := by
      rw [h_symm]
      exact hσR _ hu₀.2
    have h3 : h x z₀ ∈ R := hz₀.2
    exact add_mem (add_mem (add_mem h1 (mul_mem b.2 h2)) (mul_mem (hσR a.1 a.2) h3))
      (mul_mem (mul_mem (hσR a.1 a.2) b.2) hxx)

/-- **Exact Kneser neighbor index drop (Liu pp. 381 & 479):**
When `L'` is integral (`L' ≤ hermDual L'`) and `x ∈ L' \ Λ` with `ϖ • x ∈ Λ`,
`L' ⊓ Λ = L' ⊓ Λ₀` AND **`q * relIdx (kneserNeighbor Λ x) L' = relIdx Λ L'`**. -/
theorem kneserNeighbor_index_drop [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ)
    (σ : K ≃+* K) (hσR : ∀ c ∈ R, σ c ∈ R)
    (h : V → V → K) (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (h_symm : ∀ u v, h v u = σ (h u v))
    {L' Λ : Submodule R V}
    (hL_int : L' ≤ hermDual σ hσR h h_add_r h_smul_r h_symm L')
    {x : V} (hxL : x ∈ L') (hxΛ : x ∉ Λ) (hϖx : ϖ • x ∈ Λ) :
    let Λ₀ := kneserCore h_add_r h_smul_r Λ x
    let Λ₁ := kneserNeighbor h_add_r h_smul_r Λ x
    L' ⊓ Λ = L' ⊓ Λ₀ ∧
      Nat.card (R ⧸ Ideal.span {ϖ}) * relIdx Λ₁ L' = relIdx Λ L' := by
  intro Λ₀ Λ₁
  have hinf : L' ⊓ Λ = L' ⊓ Λ₀ := by
    apply le_antisymm
    · rintro z ⟨hzL, hzΛ⟩
      exact ⟨hzL, hzΛ, hL_int hxL z hzL⟩
    · rintro z ⟨hzL, hzΛ₀⟩
      exact ⟨hzL, hzΛ₀.1⟩
  have hxΛ₀ : x ∉ Λ₀ := fun hx0 => hxΛ hx0.1
  have hϖx₀ : ϖ • x ∈ Λ₀ := by
    refine ⟨hϖx, ?_⟩
    show h x (ϖ • x) ∈ R
    rw [subring_smul_eq ϖ x, h_smul_r]
    exact mul_mem ϖ.2 (hL_int hxL x hxL)
  have hdrop := intersection_enlarge_drop hϖ L' Λ₀ hxL hxΛ₀ hϖx₀
  rw [← relIdx_eq_of_inf_eq hinf] at hdrop
  exact ⟨hinf, hdrop⟩

/-- Commensurable self-dual step existence: if `L' ≠ Λ` are self-dual and commensurable,
there exists `x ∈ L' \ Λ` (`ϖ • x ∈ Λ`, automatic `h x x ∈ R`) giving a self-dual Kneser
neighbor `Λ₁` dropping `relIdx Λ L'` by exact factor `q`. -/
theorem selfDual_exists_step [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ)
    (σ : K ≃+* K) (hσ_idem : ∀ c : K, σ (σ c) = c)
    (hσR : ∀ c ∈ R, σ c ∈ R) (hσϖ : σ (ϖ : K) = (ϖ : K))
    (h : V → V → K) (h_add_r : ∀ u v w, h u (v + w) = h u v + h u w)
    (h_smul_r : ∀ (c : K) u v, h u (c • v) = c * h u v)
    (h_symm : ∀ u v, h v u = σ (h u v))
    {L' Λ : Submodule R V} (hne : L' ≠ Λ)
    (hL_sd : hermDual σ hσR h h_add_r h_smul_r h_symm L' = L')
    (hΛ_sd : hermDual σ hσR h h_add_r h_smul_r h_symm Λ = Λ)
    (hcomm : ∀ u ∈ L', ∃ k : ℕ, (ϖ ^ k) • u ∈ Λ) :
    ∃ x ∈ L', x ∉ Λ ∧ ϖ • x ∈ Λ ∧
      hermDual σ hσR h h_add_r h_smul_r h_symm (kneserNeighbor h_add_r h_smul_r Λ x) =
        kneserNeighbor h_add_r h_smul_r Λ x ∧
      Nat.card (R ⧸ Ideal.span {ϖ}) * relIdx (kneserNeighbor h_add_r h_smul_r Λ x) L' =
        relIdx Λ L' := by
  have hnot : ¬(L' ≤ Λ) := by
    intro hle
    have hrev : hermDual σ hσR h h_add_r h_smul_r h_symm Λ ≤
        hermDual σ hσR h h_add_r h_smul_r h_symm L' := hermDual_antitone hle
    rw [hΛ_sd, hL_sd] at hrev
    exact hne (le_antisymm hle hrev)
  rcases exists_primitive_step ϖ hnot hcomm with ⟨x, hxL, hxΛ, hϖx⟩
  have hL_int : L' ≤ hermDual σ hσR h h_add_r h_smul_r h_symm L' := hL_sd.ge
  have hxx : h x x ∈ R := hL_int hxL x hxL
  have hsd := kneserNeighbor_selfDual hϖ σ hσ_idem hσR hσϖ h h_add_r h_smul_r h_symm hΛ_sd hxΛ hϖx hxx
  have hdrop := (kneserNeighbor_index_drop hϖ σ hσR h h_add_r h_smul_r h_symm hL_int hxL hxΛ hϖx).2
  exact ⟨x, hxL, hxΛ, hϖx, hsd, hdrop⟩

omit [Module K V] [Module R V] [IsScalarTower R K V] in
/-- Surjective trace kernel bound in quadratic extensions `k_w / k_v` (valid in all characteristics,
including char 2): any surjective `k_v`-linear map `Tr : k_w →ₗ[k_v] k_v` with `Nat.card k_w = q₀ ^ 2`
and `Nat.card k_v = q₀` has kernel of exact cardinality `q₀`. -/
lemma trace_kernel_card_eq {k_v k_w : Type*} [Field k_v] [Field k_w] [Algebra k_v k_w]
    [Finite k_w] {q₀ : ℕ} (hq0_pos : 0 < q₀) (hkv : Nat.card k_v = q₀) (hkw : Nat.card k_w = q₀ ^ 2)
    (Tr : k_w →ₗ[k_v] k_v) (hTr : Function.Surjective Tr) :
    Nat.card (LinearMap.ker Tr) = q₀ := by
  have hmul := @AddSubgroup.card_ker_mul_card_of_surjective _ _ _ _ Tr.toAddMonoidHom hTr
  change Nat.card (AddMonoidHom.ker Tr.toAddMonoidHom) * Nat.card k_v = Nat.card k_w at hmul
  have hker : Nat.card (LinearMap.ker Tr) = Nat.card (AddMonoidHom.ker Tr.toAddMonoidHom) := rfl
  rw [← hker, hkv, hkw, sq] at hmul
  exact mul_right_cancel₀ hq0_pos.ne' hmul

omit [Module K V] [Module R V] [IsScalarTower R K V] in
/-- Total Kneser self-dual neighbor bound: if neighbors map into 1D `k_w`-lines of `W`
(at most `(q_w^r - 1) / (q_w - 1)` lines) with each fiber having size `≤ q₀`, total count is
`≤ q₀ * ((q_w^r - 1) / (q_w - 1))`. -/
theorem selfDual_neighbor_card_le {N L_set : Type*}
    [Finite N] [Finite L_set] (proj : N → L_set)
    {q₀ nLines : ℕ}
    (hlines : Nat.card L_set ≤ nLines)
    (hfiber : ∀ ℓ : L_set, Nat.card { x : N // proj x = ℓ } ≤ q₀) :
    Nat.card N ≤ q₀ * nLines := by
  classical
  let : Fintype N := Fintype.ofFinite N
  let : Fintype L_set := Fintype.ofFinite L_set
  have heq : N ≃ Σ ℓ : L_set, { x : N // proj x = ℓ } :=
    { toFun := fun x => ⟨proj x, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
  calc
    Nat.card N = Nat.card (Σ ℓ : L_set, { x : N // proj x = ℓ }) := Nat.card_congr heq
    _ = ∑ ℓ : L_set, Nat.card { x : N // proj x = ℓ } := by rw [Nat.card_sigma]
    _ ≤ ∑ _ℓ : L_set, q₀ := Finset.sum_le_sum (fun ℓ _ => hfiber ℓ)
    _ = Fintype.card L_set * q₀ := by simp
    _ = q₀ * Nat.card L_set := by rw [mul_comm, ← Nat.card_eq_fintype_card]
    _ ≤ q₀ * nLines := Nat.mul_le_mul_left q₀ hlines

end SelfDualHermitian

/-! ## Section 3: Multi-Place Word Reconstruction & Operator Bound Composition -/

section WordReconstruction

/-- A local step record for a lattice family `L` with return maps reducing the global index
by exact local residue cardinality `q_a ≥ 2`. -/
structure LocalMoveSystem (L A : Type*) where
  index : L → ℕ
  idx_pos : ∀ x, 0 < index x
  std : L
  std_idx : index std = 1
  idx_eq_one : ∀ x, index x = 1 → x = std
  placeQ : A → ℕ
  placeQ_ge2 : ∀ a, 2 ≤ placeQ a
  step : L → A → L
  step_inv : L → A → L
  step_left_inv : ∀ x a, step_inv (step x a) a = x
  exists_drop : ∀ x : L, x ≠ std → ∃ a : A, index (step x a) * placeQ a = index x

/-- Apply the inverse moves of a `MoveWord A n` from left to right (reversing the descent). -/
def replayInverseWord {L A : Type*} (sys : LocalMoveSystem L A) :
    ∀ n : ℕ, LiuFirstArrow.MoveWord A n → L → L
  | 0, _, cur => cur
  | n + 1, p, cur => sys.step_inv (replayInverseWord sys n p.2 cur) p.1

/-- Recursive descent choosing a nonempty `MoveWord A (n + 1)` by strong induction on `index x`. -/
noncomputable def buildWordAux {L A : Type*} (sys : LocalMoveSystem L A) :
    ∀ m : ℕ, ∀ x : L, sys.index x = m → x ≠ sys.std →
      { p : Σ n : ℕ, LiuFirstArrow.MoveWord A (n + 1) //
        replayInverseWord sys (p.1 + 1) p.2 sys.std = x ∧
        ((sys.index x : ℝ≥0∞)⁻¹ =
          LiuFirstArrow.wordWeight (fun a => (sys.placeQ a : ℝ≥0∞)⁻¹) (p.1 + 1) p.2) }
  | m, x, hm, hx => by
    classical
    let hex := sys.exists_drop x hx
    let a : A := Classical.choose hex
    have hdrop : sys.index (sys.step x a) * sys.placeQ a = sys.index x :=
      Classical.choose_spec hex
    let x' := sys.step x a
    have hpos' : 0 < sys.index x' := sys.idx_pos x'
    have hq2 : 2 ≤ sys.placeQ a := sys.placeQ_ge2 a
    have hlt : sys.index x' < m := by
      rw [← hm, ← hdrop]
      exact lt_mul_of_one_lt_right hpos' (lt_of_lt_of_le (by norm_num) hq2)
    by_cases hx' : x' = sys.std
    · refine ⟨⟨0, (a, PUnit.unit)⟩, ?_, ?_⟩
      · change sys.step_inv sys.std a = x
        rw [← hx']
        exact sys.step_left_inv x a
      · have hidx : sys.index x = sys.placeQ a := by
          rw [← hdrop, show sys.step x a = sys.std from hx', sys.std_idx, one_mul]
        simp [LiuFirstArrow.wordWeight, hidx]
    · have ih := buildWordAux sys (sys.index x') x' rfl hx'
      let p' := ih.1
      have hrec := ih.2.1
      have hwt := ih.2.2
      refine ⟨⟨p'.1 + 1, (a, p'.2)⟩, ?_, ?_⟩
      · change sys.step_inv (replayInverseWord sys (p'.1 + 1) p'.2 sys.std) a = x
        rw [hrec]
        exact sys.step_left_inv x a
      · change ((sys.index x : ℝ≥0∞)⁻¹) =
          ((sys.placeQ a : ℝ≥0∞)⁻¹) *
            LiuFirstArrow.wordWeight (fun a => (sys.placeQ a : ℝ≥0∞)⁻¹) (p'.1 + 1) p'.2
        rw [← hwt, ← hdrop, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hpos'.ne'))
            (Or.inl (ENNReal.natCast_ne_top (sys.index x'))),
          mul_comm]

/-- **Multi-place word-reversal embedding theorem:**
Every non-identity lattice configuration `x ≠ std` maps **injectively** to a nonempty move word
`Σ n, MoveWord A (n + 1)` whose multiplicative inverse-index weight matches `(index x)⁻¹`. -/
theorem lattice_word_reconstruction_embedding {L A : Type*} (sys : LocalMoveSystem L A) :
    ∃ word : { x : L // x ≠ sys.std } ↪ (Σ n : ℕ, LiuFirstArrow.MoveWord A (n + 1)),
      ∀ x : { x : L // x ≠ sys.std },
        ((sys.index x.1 : ℝ≥0∞)⁻¹) =
          LiuFirstArrow.wordWeight (fun a => (sys.placeQ a : ℝ≥0∞)⁻¹) _ (word x).2 := by
  classical
  let f : { x : L // x ≠ sys.std } → (Σ n : ℕ, LiuFirstArrow.MoveWord A (n + 1)) :=
    fun x => (buildWordAux sys (sys.index x.1) x.1 rfl x.2).1
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    have h₁ := (buildWordAux sys (sys.index x₁.1) x₁.1 rfl x₁.2).2.1
    have h₂ := (buildWordAux sys (sys.index x₂.1) x₂.1 rfl x₂.2).2.1
    change replayInverseWord sys ((f x₁).1 + 1) (f x₁).2 sys.std = x₁.1 at h₁
    change replayInverseWord sys ((f x₂).1 + 1) (f x₂).2 sys.std = x₂.1 at h₂
    rw [heq, h₂] at h₁
    exact Subtype.ext h₁.symm
  refine ⟨⟨f, hf_inj⟩, fun x => (buildWordAux sys (sys.index x.1) x.1 rfl x.2).2.2⟩

/-- **Composition with `LiuFirstArrow.chosenWord_operator_bound`:**
Once the local operator terms `‖T x‖ ≤ q-weight` along the reconstructed word and single-step
budget satisfies `∑' a, w a ≤ η < 1`, the spherical return series converges in operator norm
and satisfies `‖∑' x, T x‖ ≤ η / (1 - η)`. -/
theorem spherical_return_operator_bound {L A E 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (sys : LocalMoveSystem L A) (w : A → ℝ≥0∞)
    (T : { x : L // x ≠ sys.std } → E →L[𝕜] E)
    (word : { x : L // x ≠ sys.std } ↪ (Σ n : ℕ, LiuFirstArrow.MoveWord A (n + 1)))
    (hTerm : ∀ x, (‖T x‖₊ : ℝ≥0∞) ≤ LiuFirstArrow.wordWeight w _ (word x).2)
    (η : ℝ) (hη : 0 ≤ η) (hlt : η < 1) (hStep : (∑' a, w a) ≤ ENNReal.ofReal η) :
    Summable T ∧ ‖(∑' x, T x)‖ ≤ η / (1 - η) :=
  LiuFirstArrow.chosenWord_operator_bound w word T hTerm η hη hlt hStep

/-- Geometric finite-sum identity `(q - 1) * ∑_{i < r} q^i + 1 = q^r`. -/
lemma geom_sum_mul_sub_one (q r : ℕ) (hq : 1 ≤ q) :
    (q - 1) * (∑ i ∈ Finset.range r, q ^ i) + 1 = q ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((q - 1) * q ^ r) 1, ← add_assoc, ih]
    calc q ^ r + (q - 1) * q ^ r = (1 + (q - 1)) * q ^ r := by ring
    _ = q * q ^ r := by rw [Nat.add_sub_cancel' hq]
    _ = q ^ (r + 1) := by rw [pow_succ']

/-- Split-pair per-place step weight bound (Liu p. 381):
`2 * ∑_{i < r} q^i ≤ 2 * q^r` when `q ≥ 2`. -/
lemma split_step_count_le (q r : ℕ) (hq : 2 ≤ q) :
    2 * (∑ i ∈ Finset.range r, q ^ i) ≤ 2 * q ^ r := by
  have h1 : ∑ i ∈ Finset.range r, q ^ i ≤ q ^ r := by
    have hm := geom_sum_mul_sub_one q r (by omega)
    have hq1 : 1 ≤ q - 1 := by omega
    calc ∑ i ∈ Finset.range r, q ^ i ≤ (q - 1) * ∑ i ∈ Finset.range r, q ^ i :=
          Nat.le_mul_of_pos_left _ hq1
      _ ≤ (q - 1) * ∑ i ∈ Finset.range r, q ^ i + 1 := Nat.le_succ _
      _ = q ^ r := hm
  exact Nat.mul_le_mul_left 2 h1

/-- Nonsplit self-dual per-place count bound (valid in all characteristics, Liu p. 381 & 479):
Since `q_w = q₀² ≥ 4` gives `q₀ ≤ q_w - 1`, `q₀ * ∑_{i < r} q_w^i ≤ q_w^r ≤ 2 * q_w^r`. -/
lemma nonsplit_step_count_le (q₀ r : ℕ) (hq0 : 2 ≤ q₀) :
    q₀ * (∑ i ∈ Finset.range r, (q₀ ^ 2) ^ i) ≤ 2 * (q₀ ^ 2) ^ r := by
  have hqw : 4 ≤ q₀ ^ 2 := by nlinarith
  have hq0_le : q₀ ≤ q₀ ^ 2 - 1 := by
    have hsq : q₀ + 1 ≤ q₀ ^ 2 := by nlinarith
    omega
  have hm := geom_sum_mul_sub_one (q₀ ^ 2) r (by omega)
  have hle1 : q₀ * ∑ i ∈ Finset.range r, (q₀ ^ 2) ^ i ≤ (q₀ ^ 2) ^ r := by
    calc q₀ * ∑ i ∈ Finset.range r, (q₀ ^ 2) ^ i
        ≤ (q₀ ^ 2 - 1) * ∑ i ∈ Finset.range r, (q₀ ^ 2) ^ i := Nat.mul_le_mul_right _ hq0_le
      _ ≤ (q₀ ^ 2 - 1) * ∑ i ∈ Finset.range r, (q₀ ^ 2) ^ i + 1 := Nat.le_succ _
      _ = (q₀ ^ 2) ^ r := hm
  omega

/-- Explicit degree threshold for Liu's half-norm condition (`18 * degE < 2^(2r)` ⇒ `6 * degE / 2^(2r) < 1/3`
and `η / (1 - η) < 1/2`). -/
theorem liu_half_norm_threshold {degE r : ℕ} (hdeg : 18 * degE < 2 ^ (2 * r)) :
    let η : ℝ := 6 * (degE : ℝ) / ((2 : ℝ) ^ (2 * r))
    0 ≤ η ∧ η < 1 / 3 ∧ η / (1 - η) < 1 / 2 := by
  intro η
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) := by positivity
  have hnonneg : 0 ≤ η := by dsimp only [η]; positivity
  have hlt_real : (18 : ℝ) * (degE : ℝ) < (2 : ℝ) ^ (2 * r) := by exact_mod_cast hdeg
  have hlt13 : η < 1 / 3 := by
    dsimp only [η]
    rw [div_lt_div_iff₀ hpow_pos (by norm_num)]
    linarith
  have hlt12 : η / (1 - η) < 1 / 2 := by
    have hsub_pos : 0 < 1 - η := by linarith
    rw [div_lt_div_iff₀ hsub_pos (by norm_num)]
    linarith
  exact ⟨hnonneg, hlt13, hlt12⟩

end WordReconstruction

end LiuLatticeReconstruction

#print axioms LiuLatticeReconstruction.intersection_enlarge_drop
#print axioms LiuLatticeReconstruction.split_dual_intersection_eq
#print axioms LiuLatticeReconstruction.split_pair_index_drop
#print axioms LiuLatticeReconstruction.dual_enlarge_bidual_eq
#print axioms LiuLatticeReconstruction.split_pair_index_drop_dual
#print axioms LiuLatticeReconstruction.split_pair_exists_step
#print axioms LiuLatticeReconstruction.card_1d_subspaces_le
#print axioms LiuLatticeReconstruction.split_enlargements_le
#print axioms LiuLatticeReconstruction.kneserNeighbor_selfDual
#print axioms LiuLatticeReconstruction.kneserNeighbor_index_drop
#print axioms LiuLatticeReconstruction.selfDual_exists_step
#print axioms LiuLatticeReconstruction.trace_kernel_card_eq
#print axioms LiuLatticeReconstruction.selfDual_neighbor_card_le
#print axioms LiuLatticeReconstruction.lattice_word_reconstruction_embedding
#print axioms LiuLatticeReconstruction.spherical_return_operator_bound
#print axioms LiuLatticeReconstruction.liu_half_norm_threshold
