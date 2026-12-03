import LiuMomentBridge
import PartIItoVInterface
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Proposition 22.1, Hadamard Covolume, and Shared-Tuple Bridge to `PartIItoVInterface`

Connects Astra/Codex's §16.2 span witness (`LIU_PROP5_1_SPAN_20261202/LiuSpan.lean`) and
`RHAssembly.Prop5_1.Moments` to `RHAssembly.PartsIItoV.PartsIItoVThreePillarWitness`
(`RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202/PartIItoVInterface.lean`):

1. `hadamard_gram_det_le_prod_norm_sq` & `hadamard_covolume_of_pointwise_norm_sq`:
   proved Hadamard determinant bound for complex Gram matrices via `LinearMap.normDet_sq_eq_det_gram`
   and `gramSchmidtOrthonormalBasis_det`.
2. `extract_marked_tuple_basis`: extracts one shared linearly independent basis tuple
   `y : Fin n → A.goodSpace` from `translatedSpan A.marked A.ramifiedSource t` generated
   by `{A.marked g ϕ | g ∈ t, ϕ ∈ S_gen}`.
3. `clearing_index_of_span_budget`: combines `Prop 16.2`'s `5 D log(1 + 2 b_p^2)` budget with
   `Prop 22.1`'s `Ind(y) ≤ 2 |t| dim(S) f a B^3` clearing bound to obtain `δ ≤ D I_0`.
4. `proposition5_1_of_moments_and_prop22_1`, `parts_II_to_V_witness_of_marked_datum`, and
   `rh_of_liu_18480_marked_arithmetic_witness`: full conditional bridge from
   (`FirstMoment`, `MixedMoment`, `Prop22_1MarkedInput`, `Prop5_2CompletionOnTuple`,
   `MultiplicityFloorAndScaleWitness`) to `RiemannHypothesis`, zero RH/GRH assumptions.

Prepared for `saphir` (Vision seat), coordinating with Astra/Codex (`LIU_PROP5_1_SPAN_20261202`).
-/

noncomputable section

namespace RHAssembly.Prop22_1

open Module LiuSpan RHAssembly RHAssembly.PartVI.AnalyticBridge
  RHAssembly.PartsIItoV RHAssembly.Prop5_1.Moments
open scoped BigOperators InnerProductSpace

section Hadamard

/-- Complex Gram matrix `G_{i,j} = ⟪v i, v j⟫`. -/
abbrev gramMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (v : Fin n → E) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.gram ℂ v

/-- **Hadamard's Inequality for Complex Gram Matrices:**
`0 ≤ (Matrix.gram ℂ v).det.re ≤ ∏ i, ‖v i‖ ^ 2`. -/
theorem hadamard_gram_det_le_prod_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (v : Fin n → E) :
    0 ≤ (gramMatrix v).det.re ∧ (gramMatrix v).det.re ≤ ∏ i : Fin n, ‖v i‖ ^ 2 := by
  by_cases hli : LinearIndependent ℂ v
  · let W : Submodule ℂ E := Submodule.span ℂ (Set.range v)
    let v' : Fin n → W := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hli' : LinearIndependent ℂ v' := by
      refine hli.of_comp W.subtype
    have hdim : finrank ℂ W = Fintype.card (Fin n) := by
      simpa using (finrank_span_eq_card hli)
    let gso : OrthonormalBasis (Fin n) ℂ W :=
      InnerProductSpace.gramSchmidtOrthonormalBasis hdim v'
    let f : W →ₗ[ℂ] W := gso.toBasis.constr ℂ v'
    have hgram_eq : gramMatrix v' = gramMatrix v := rfl
    have hnormDet_sq : ((f.normDet ^ 2 : ℝ) : ℂ) = (gramMatrix v).det := by
      have hfv : (fun i => f (gso i)) = v' := by
        ext i
        simp [f]
      dsimp [gramMatrix] at hgram_eq ⊢
      rw [← hgram_eq, ← hfv]
      exact LinearMap.normDet_sq_eq_det_gram f gso
    have hre_eq : (gramMatrix v).det.re = f.normDet ^ 2 := by
      have h := congrArg Complex.re hnormDet_sq
      rw [Complex.ofReal_re] at h
      exact h.symm
    have hnonneg : 0 ≤ (gramMatrix v).det.re := by
      rw [hre_eq]
      positivity
    have hnormDet_eq : f.normDet = ‖gso.toBasis.det v'‖ := by
      rw [f.normDet_eq_norm_det, ← LinearMap.det_toMatrix gso.toBasis f]
      have hdet_eq : (LinearMap.toMatrix gso.toBasis gso.toBasis f).det = gso.toBasis.det v' := by
        rw [gso.toBasis.det_apply]
        congr 1
        ext j i
        simp [f, LinearMap.toMatrix_apply, Basis.toMatrix_apply]
      rw [hdet_eq]
    have hprod_inner : ‖gso.toBasis.det v'‖ = ∏ i : Fin n, ‖inner ℂ (gso i) (v' i)‖ := by
      rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det hdim v', norm_prod]
    have hcs : ∀ i : Fin n, ‖inner ℂ (gso i) (v' i)‖ ≤ ‖v i‖ := by
      intro i
      have h1 : ‖inner ℂ (gso i) (v' i)‖ ≤ ‖gso i‖ * ‖v' i‖ := norm_inner_le_norm _ _
      have hg : ‖gso i‖ = 1 := gso.orthonormal.1 i
      have hvnorm : ‖v' i‖ = ‖v i‖ := rfl
      simpa [hg, hvnorm] using h1
    have hnormDet_le : f.normDet ≤ ∏ i : Fin n, ‖v i‖ := by
      rw [hnormDet_eq, hprod_inner]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hcs i)
    have hsq_le : f.normDet ^ 2 ≤ ∏ i : Fin n, ‖v i‖ ^ 2 := by
      calc
        f.normDet ^ 2 ≤ (∏ i : Fin n, ‖v i‖) ^ 2 :=
          pow_le_pow_left₀ (LinearMap.normDet_nonneg f) hnormDet_le 2
        _ = ∏ i : Fin n, ‖v i‖ ^ 2 := by rw [Finset.prod_pow]
    rw [hre_eq]
    exact ⟨by positivity, hsq_le⟩
  · have hzero : (gramMatrix v).det = 0 := by
      by_contra hne
      exact hli (Matrix.linearIndependent_of_det_gram_ne_zero hne)
    rw [hzero]
    simp only [Complex.zero_re, le_refl, true_and]
    exact Finset.prod_nonneg fun i _ => sq_nonneg _

/-- If every vector in an `n`-tuple satisfies `‖v i‖ ^ 2 ≤ exp U`, then the real part of the
Gram determinant satisfies `0 ≤ det(Gram v).re ≤ exp (n * U)`. -/
theorem hadamard_covolume_of_pointwise_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (v : Fin n → E) {U : ℝ} (hnorm : ∀ i : Fin n, ‖v i‖ ^ 2 ≤ Real.exp U) :
    0 ≤ (gramMatrix v).det.re ∧ (gramMatrix v).det.re ≤ Real.exp ((n : ℝ) * U) := by
  have had := hadamard_gram_det_le_prod_norm_sq v
  refine ⟨had.1, had.2.trans ?_⟩
  calc
    (∏ i : Fin n, ‖v i‖ ^ 2)
        ≤ ∏ _i : Fin n, Real.exp U :=
          Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ => hnorm i)
    _ = (Real.exp U) ^ n := by simp
    _ = Real.exp ((n : ℝ) * U) := by rw [← Real.exp_nat_mul]

/-- Logarithmic covolume upper bound `log (det(Gram v).re) ≤ n * U` when `0 < det(Gram v).re`. -/
theorem log_gram_det_le_of_pointwise_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (v : Fin n → E) {U : ℝ} (hpos : 0 < (gramMatrix v).det.re)
    (hnorm : ∀ i : Fin n, ‖v i‖ ^ 2 ≤ Real.exp U) :
    Real.log (gramMatrix v).det.re ≤ (n : ℝ) * U := by
  have hle := (hadamard_covolume_of_pointwise_norm_sq v hnorm).2
  calc
    Real.log (gramMatrix v).det.re ≤ Real.log (Real.exp ((n : ℝ) * U)) :=
      Real.log_le_log hpos hle
    _ = (n : ℝ) * U := Real.log_exp _

end Hadamard

section SharedTupleAndBridge

variable {G X T : Type*} [Group G]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

omit [FiniteDimensional ℂ X] in
/-- **Shared Tuple Basis Extraction:** Given a spanning subset `S_gen ⊆ A.ramifiedSource`
and a translate set `t : Finset G`, extracts one linearly independent tuple `y : Fin n → A.goodSpace`
spanning `translatedSpan A.marked A.ramifiedSource t`, with `n = finrank ℂ (translatedSpan ...)`
and every `y i` equal to `A.marked g ϕ` for some `g ∈ t`, `ϕ ∈ S_gen`. -/
theorem extract_marked_tuple_basis
    (A : MarkedPeterssonDatum G X T) (t : Finset G)
    (S_gen : Set X) (hS_sub : S_gen ⊆ (A.ramifiedSource : Set X))
    (hS_span : Submodule.span ℂ S_gen = A.ramifiedSource) :
    ∃ (n : ℕ) (y : Fin n → A.goodSpace),
      n = finrank ℂ (translatedSpan A.marked A.ramifiedSource t) ∧
      n ≤ finrank ℂ A.goodSpace ∧
      LinearIndependent ℂ y ∧
      (∀ i : Fin n, ∃ g ∈ t, ∃ ϕ ∈ S_gen, y i = A.marked g ϕ) := by
  classical
  let G_set : Set A.goodSpace := {w | ∃ g ∈ t, ∃ ϕ ∈ S_gen, w = A.marked g ϕ}
  have hspan_eq : Submodule.span ℂ G_set = translatedSpan A.marked A.ramifiedSource t := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w ⟨g, hg, ϕ, hϕ, rfl⟩
      have hle : Submodule.map (A.marked g) A.ramifiedSource ≤
          translatedSpan A.marked A.ramifiedSource t :=
        Finset.le_sup (f := fun g => Submodule.map (A.marked g) A.ramifiedSource) hg
      exact hle (Submodule.mem_map_of_mem (hS_sub hϕ))
    · rw [translatedSpan, Finset.sup_le_iff]
      intro g hg
      rw [Submodule.map_le_iff_le_comap, ← hS_span, Submodule.span_le]
      intro ϕ hϕ
      exact Submodule.subset_span ⟨g, hg, ϕ, hϕ, rfl⟩
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent ℂ G_set
  have hfin : Finite s := hli_s.finite
  let e : Fin (Nat.card s) ≃ s := (Finite.equivFin s).symm
  let n : ℕ := Nat.card s
  let y : Fin n → A.goodSpace := fun i => (e i : A.goodSpace)
  have hli_y : LinearIndependent ℂ y := hli_s.comp e e.injective
  have hrange_y : Submodule.span ℂ (Set.range y) = translatedSpan A.marked A.ramifiedSource t := by
    have hrange_eq : Set.range y = s := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    rw [hrange_eq, hspan_s, hspan_eq]
  have hdim : finrank ℂ (translatedSpan A.marked A.ramifiedSource t) = n := by
    rw [← hrange_y, finrank_span_eq_card hli_y, Fintype.card_fin]
  refine ⟨n, y, hdim.symm, ?_, hli_y, ?_⟩
  · rw [← hdim]
    exact Submodule.finrank_le _
  · intro i
    exact hs_sub (e i).2

/-- **Clearing Index Budget Combination:** Combines `Prop 16.2`'s cardinality budget
`|t| * dim(S) ≤ 5 * D * log(1 + 2 * b_p^2)` with `Prop 22.1`'s clearing bound
`delta ≤ 2 * |t| * dim(S) * f * a * (log b_p)^3` to deduce Liu's `Prop 5.3` index inequality
`delta ≤ D * (10 * (f * a) * (log b_p)^3 * log(1 + 2 * b_p^2))`. -/
theorem clearing_index_of_span_budget
    {card_t dimS D b_p f a delta : ℝ}
    (hb_p : 1 ≤ b_p) (hfa : 0 ≤ f * a)
    (hbudget : card_t * dimS ≤ 5 * D * Real.log (1 + 2 * b_p ^ 2))
    (hclearing : delta ≤ 2 * card_t * dimS * (f * a) * (Real.log b_p) ^ 3) :
    delta ≤ D * (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2)) := by
  have hlog_nn : 0 ≤ Real.log b_p := Real.log_nonneg hb_p
  have hfac_nn : 0 ≤ 2 * (f * a) * (Real.log b_p) ^ 3 := by positivity
  calc
    delta ≤ (2 * (f * a) * (Real.log b_p) ^ 3) * (card_t * dimS) := by linarith
    _ ≤ (2 * (f * a) * (Real.log b_p) ^ 3) * (5 * D * Real.log (1 + 2 * b_p ^ 2)) :=
          mul_le_mul_of_nonneg_left hbudget hfac_nn
    _ = D * (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2)) := by ring

/-- **Typed `Proposition 22.1` Arithmetic Input on `MarkedPeterssonDatum A`:**
Supplies the everywhere-integral spanning set `S_gen ⊆ A.ramifiedSource`, archimedean lift
embeddings `Θ_embed`, the uniform pointwise norm bound `‖Θ_embed σ (A.marked g ϕ)‖^2 ≤ exp(A - m*R + L)`,
and the integral-clearing index `indBound t ≤ 2 * |t| * dim(S) * f * a * (log b_p)^3`
for the same family `A.marked`. -/
structure Prop22_1MarkedInput
    (A : MarkedPeterssonDatum G X T)
    (ι_aut E_arch : Type*) [NormedAddCommGroup E_arch] [InnerProductSpace ℂ E_arch]
    [FiniteDimensional ℂ E_arch]
    (b_p A_scale f a m R : ℝ) : Type _ where
  S_gen : Set X
  hS_sub : S_gen ⊆ (A.ramifiedSource : Set X)
  hS_span : Submodule.span ℂ S_gen = A.ramifiedSource
  Θ_embed : ι_aut → A.goodSpace →ₗ[ℂ] E_arch
  hnorm_sq :
    ∀ σ : ι_aut, ∀ g : G, ∀ ϕ ∈ S_gen,
      ‖Θ_embed σ (A.marked g ϕ)‖ ^ 2 ≤ Real.exp (A_scale - m * R + f * a * (Real.log b_p) ^ 4)
  indBound : Finset G → ℝ
  hind_le :
    ∀ t : Finset G,
      indBound t ≤ 2 * (t.card : ℝ) * (finrank ℂ A.ramifiedSource : ℝ) *
        (f * a) * (Real.log b_p) ^ 3

/-- **Typed `Proposition 5.2` / `§45` Completion Witness on the Shared Tuple `y`:**
Ties `c`, `delta := p22.indBound t`, `n_d`, `s`, `j_gamma`, `j_Z`, `x1` directly to the SAME
tuple extracted from `proposition16_2_of_moments` and `p22`. -/
structure Prop5_2CompletionOnTuple
    (t : Finset G) (n_d : ℕ) (D b_p A_scale f a m R c delta : ℝ) : Type where
  s : ℝ
  j_gamma : ℝ
  j_Z : ℝ
  x1 : ℝ
  hb_p_ge : 3 ≤ b_p
  hlog_bp : 128 ≤ Real.log b_p
  hb_p_le : b_p ≤ f * a * (Real.log b_p) ^ 4
  hD_pos : 0 < D
  hfa_nonneg : 0 ≤ f * a
  hprod : 0 ≤ c + 2 * delta + s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma) + j_Z
  hjZ : j_Z ≤ D * (b_p + f * a * (Real.log b_p) ^ 4 - A_scale)
  hj_gamma : j_gamma ≤ b_p
  hx1_ge : 1 ≤ x1
  hx1_pow4 : x1 ^ 4 ≤ b_p
  hs_nonneg : 0 ≤ s
  hs_le : s ≤ 4 * D / b_p ^ 2
  hcov : c ≤ (n_d : ℝ) * (A_scale - m * R + f * a * (Real.log b_p) ^ 4)
  hAL : 0 ≤ A_scale + f * a * (Real.log b_p) ^ 4

/-- **Combined `Proposition 5.1` Construction on `MarkedPeterssonDatum A`:**
From `FirstMoment A b_p`, `MixedMoment A b_p`, `MarkedNormalization A`, the §6 codimension bound,
and `Prop22_1MarkedInput`, constructs the single translate set `t` and shared independent basis tuple
`y : Fin n_d → A.goodSpace` with `(1 - 4/b_p^2) * D ≤ n_d ≤ D`, uniform Gram covolume bound
`det(Gram (Θ_embed σ ∘ y)).re ≤ exp(n_d * (A - m * R + L))`, and clearing index bound
`p22.indBound t ≤ D * (10 * (f * a) * (log b_p)^3 * log(1 + 2 * b_p^2))`. -/
theorem proposition5_1_of_moments_and_prop22_1 [Fintype G]
    (A : MarkedPeterssonDatum G X T)
    {ι_aut E_arch : Type*} [NormedAddCommGroup E_arch] [InnerProductSpace ℂ E_arch]
    [FiniteDimensional ℂ E_arch]
    {b_p A_scale f a m R : ℝ}
    (hb_ge9 : 9 ≤ b_p) (hb_ge1 : 1 ≤ b_p) (hfa : 0 ≤ f * a)
    (hD : 0 < (finrank ℂ A.goodSpace : ℝ)) (hd : 0 < (finrank ℂ X : ℝ))
    (hnormal : MarkedNormalization A)
    (hcodim : (finrank ℂ X : ℝ) - (finrank ℂ A.ramifiedSource : ℝ) ≤
      b_p ^ (-8 : ℤ) * (finrank ℂ X : ℝ))
    (hfirst : FirstMoment A b_p) (hmixed : MixedMoment A b_p)
    (p22 : Prop22_1MarkedInput A ι_aut E_arch b_p A_scale f a m R) :
    ∃ (t : Finset G) (n_d : ℕ) (y : Fin n_d → A.goodSpace),
      (1 - 4 / b_p ^ 2) * (finrank ℂ A.goodSpace : ℝ) ≤ (n_d : ℝ) ∧
      (n_d : ℝ) ≤ (finrank ℂ A.goodSpace : ℝ) ∧
      LinearIndependent ℂ y ∧
      (∀ σ : ι_aut,
        0 ≤ (gramMatrix (fun i => p22.Θ_embed σ (y i))).det.re ∧
        (gramMatrix (fun i => p22.Θ_embed σ (y i))).det.re ≤
          Real.exp ((n_d : ℝ) * (A_scale - m * R + f * a * (Real.log b_p) ^ 4))) ∧
      p22.indBound t ≤
        (finrank ℂ A.goodSpace : ℝ) *
          (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2)) := by
  obtain ⟨t, hcost, hrank⟩ :=
    proposition16_2_of_moments A hb_ge9 hD hd hnormal hcodim hfirst hmixed
  obtain ⟨n_d, y, hn_eq, hn_le, hli, hy_mem⟩ :=
    extract_marked_tuple_basis A t p22.S_gen p22.hS_sub p22.hS_span
  have hcov : ∀ σ : ι_aut,
      0 ≤ (gramMatrix (fun i => p22.Θ_embed σ (y i))).det.re ∧
      (gramMatrix (fun i => p22.Θ_embed σ (y i))).det.re ≤
        Real.exp ((n_d : ℝ) * (A_scale - m * R + f * a * (Real.log b_p) ^ 4)) := by
    intro σ
    refine hadamard_covolume_of_pointwise_norm_sq (fun i => p22.Θ_embed σ (y i)) fun i => ?_
    obtain ⟨g, _, ϕ, hϕ, hyi⟩ := hy_mem i
    rw [hyi]
    exact p22.hnorm_sq σ g ϕ hϕ
  have hclear := clearing_index_of_span_budget hb_ge1 hfa hcost (p22.hind_le t)
  refine ⟨t, n_d, y, ?_, ?_, hli, hcov, hclear⟩
  · rw [hn_eq]
    exact hrank
  · exact_mod_cast hn_le

/-- **Full Assembly Adapter into `PartIItoVInterface.PartsIItoVThreePillarWitness`:**
Builds a complete `PartsIItoVThreePillarWitness q0 d y ε φ` from Astra's `FirstMoment`/`MixedMoment`
and `MarkedNormalization` inputs, `Prop22_1MarkedInput`, a paired `Prop5_2CompletionOnTuple`
on the extracted shared tuple `(t, n_d)`, and `MultiplicityFloorAndScaleWitness`.
Note: Constructing these arithmetic inputs unconditionally remains the open Parts II–V frontier. -/
theorem nonempty_parts_II_to_V_witness_of_marked_datum [Fintype G]
    {q0 d : ℕ} [Fact d.Prime] {y_cut ε φ : ℝ}
    (A : MarkedPeterssonDatum G X T)
    {ι_aut E_arch : Type*} [NormedAddCommGroup E_arch] [InnerProductSpace ℂ E_arch]
    [FiniteDimensional ℂ E_arch]
    {b_p A_scale f a m R : ℝ}
    (hD : 0 < (finrank ℂ A.goodSpace : ℝ)) (hd : 0 < (finrank ℂ X : ℝ))
    (hnormal : MarkedNormalization A)
    (hcodim : (finrank ℂ X : ℝ) - (finrank ℂ A.ramifiedSource : ℝ) ≤
      b_p ^ (-8 : ℤ) * (finrank ℂ X : ℝ))
    (hfirst : FirstMoment A b_p) (hmixed : MixedMoment A b_p)
    (p22 : Prop22_1MarkedInput A ι_aut E_arch b_p A_scale f a m R)
    (p52 :
      ∀ (t : Finset G) (n_d : ℕ) (c : ℝ),
        (1 - 4 / b_p ^ 2) * (finrank ℂ A.goodSpace : ℝ) ≤ (n_d : ℝ) →
        (n_d : ℝ) ≤ (finrank ℂ A.goodSpace : ℝ) →
        p22.indBound t ≤
          (finrank ℂ A.goodSpace : ℝ) *
            (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2)) →
        c = (n_d : ℝ) * (A_scale - m * R + f * a * (Real.log b_p) ^ 4) →
        Prop5_2CompletionOnTuple t n_d (finrank ℂ A.goodSpace : ℝ) b_p A_scale f a m R c
          (p22.indBound t))
    (hmul : MultiplicityFloorAndScaleWitness q0 d y_cut ε φ b_p f a m R)
    (hb_ge9 : 9 ≤ b_p) (hb_ge1 : 1 ≤ b_p) (hfa : 0 ≤ f * a) :
    Nonempty (PartsIItoVThreePillarWitness q0 d y_cut ε φ) := by
  obtain ⟨t, n_d, _y_tup, hrank_lo, hrank_hi, _hli, _hcov_gram, hclear⟩ :=
    proposition5_1_of_moments_and_prop22_1 A hb_ge9 hb_ge1 hfa hD hd hnormal hcodim
      hfirst hmixed p22
  let c : ℝ := (n_d : ℝ) * (A_scale - m * R + f * a * (Real.log b_p) ^ 4)
  let comp52 := p52 t n_d c hrank_lo hrank_hi hclear rfl
  refine ⟨{
    b_p := b_p
    A := A_scale
    D := (finrank ℂ A.goodSpace : ℝ)
    f := f
    a := a
    m := m
    R := R
    pillar1 :=
      { c := c
        delta := p22.indBound t
        s := comp52.s
        j_gamma := comp52.j_gamma
        j_Z := comp52.j_Z
        x1 := comp52.x1
        hb_p_ge := comp52.hb_p_ge
        hlog_bp := comp52.hlog_bp
        hb_p_le := comp52.hb_p_le
        hD_pos := comp52.hD_pos
        hfa_nonneg := comp52.hfa_nonneg
        hprod := comp52.hprod
        hjZ := comp52.hjZ
        hj_gamma := comp52.hj_gamma
        hx1_ge := comp52.hx1_ge
        hx1_pow4 := comp52.hx1_pow4
        hs_nonneg := comp52.hs_nonneg
        hs_le := comp52.hs_le
        hdelta := hclear
        hAL := comp52.hAL }
    pillar2 :=
      { n_d := (n_d : ℝ)
        hcov := comp52.hcov
        hn_lower := hrank_lo
        hn_upper := hrank_hi }
    pillar3 := hmul }⟩

/-- Explicit `PartsIItoVThreePillarWitness` extracted from `nonempty_parts_II_to_V_witness_of_marked_datum`. -/
def parts_II_to_V_witness_of_marked_datum [Fintype G]
    {q0 d : ℕ} [Fact d.Prime] {y_cut ε φ : ℝ}
    (A : MarkedPeterssonDatum G X T)
    {ι_aut E_arch : Type*} [NormedAddCommGroup E_arch] [InnerProductSpace ℂ E_arch]
    [FiniteDimensional ℂ E_arch]
    {b_p A_scale f a m R : ℝ}
    (hD : 0 < (finrank ℂ A.goodSpace : ℝ)) (hd : 0 < (finrank ℂ X : ℝ))
    (hnormal : MarkedNormalization A)
    (hcodim : (finrank ℂ X : ℝ) - (finrank ℂ A.ramifiedSource : ℝ) ≤
      b_p ^ (-8 : ℤ) * (finrank ℂ X : ℝ))
    (hfirst : FirstMoment A b_p) (hmixed : MixedMoment A b_p)
    (p22 : Prop22_1MarkedInput A ι_aut E_arch b_p A_scale f a m R)
    (p52 :
      ∀ (t : Finset G) (n_d : ℕ) (c : ℝ),
        (1 - 4 / b_p ^ 2) * (finrank ℂ A.goodSpace : ℝ) ≤ (n_d : ℝ) →
        (n_d : ℝ) ≤ (finrank ℂ A.goodSpace : ℝ) →
        p22.indBound t ≤
          (finrank ℂ A.goodSpace : ℝ) *
            (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2)) →
        c = (n_d : ℝ) * (A_scale - m * R + f * a * (Real.log b_p) ^ 4) →
        Prop5_2CompletionOnTuple t n_d (finrank ℂ A.goodSpace : ℝ) b_p A_scale f a m R c
          (p22.indBound t))
    (hmul : MultiplicityFloorAndScaleWitness q0 d y_cut ε φ b_p f a m R)
    (hb_ge9 : 9 ≤ b_p) (hb_ge1 : 1 ≤ b_p) (hfa : 0 ≤ f * a) :
    PartsIItoVThreePillarWitness q0 d y_cut ε φ :=
  Classical.choice
    (nonempty_parts_II_to_V_witness_of_marked_datum A hD hd hnormal hcodim hfirst hmixed p22 p52
      hmul hb_ge9 hb_ge1 hfa)

/-- **Conditional Canonical RH Bridge from Astra's `MarkedPeterssonDatum` Architecture:**
Given an arithmetic realization of `MarkedPeterssonDatum` together with `FirstMoment`,
`MixedMoment`, `MarkedNormalization`, §6 codimension, `Prop22_1MarkedInput`, the paired
`Prop5_2CompletionOnTuple`, and `MultiplicityFloorAndScaleWitness` on `LiuPrimeClass 18480 9239`
for each strip box `(β, H0)`, `RiemannHypothesis` follows cleanly via
`PartIItoVInterface.rh_of_liu_18480_three_pillar_witness`.
Zero RH or GRH assumptions are smuggled anywhere in this derivation. -/
theorem rh_of_liu_18480_marked_arithmetic_witness
    (hWitness :
      ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
        ∀ d ∈ LiuPrimeClass 18480 9239, ∀ [Fact d.Prime],
          ∃ ε φ X0 : ℝ,
            0 < ε ∧ ε < 1 / 100 ∧ -(1 / 2 : ℝ) + 6 * ε < β - 1 ∧
            0 ≤ φ ∧ 2 ≤ X0 ∧
            2 * (64 * φ + 3) + 2 * (Real.log 4 + 4) ≤ X0 ^ ((β - 1) - (-(1 / 2 : ℝ) + 6 * ε)) ∧
            (∀ y_cut : ℝ, X0 ≤ y_cut →
              ∃ (G : Type) (_ : Group G) (_ : Fintype G)
                (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : FiniteDimensional ℂ X)
                (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℂ T) (_ : FiniteDimensional ℂ T)
                (A : MarkedPeterssonDatum G X T)
                (ι_aut E_arch : Type) (_ : NormedAddCommGroup E_arch) (_ : InnerProductSpace ℂ E_arch)
                (_ : FiniteDimensional ℂ E_arch)
                (b_p A_scale f a m R : ℝ),
                0 < (finrank ℂ A.goodSpace : ℝ) ∧
                0 < (finrank ℂ X : ℝ) ∧
                MarkedNormalization A ∧
                (finrank ℂ X : ℝ) - (finrank ℂ A.ramifiedSource : ℝ) ≤
                  b_p ^ (-8 : ℤ) * (finrank ℂ X : ℝ) ∧
                FirstMoment A b_p ∧
                MixedMoment A b_p ∧
                9 ≤ b_p ∧ 1 ≤ b_p ∧ 0 ≤ f * a ∧
                ∃ (p22 : Prop22_1MarkedInput A ι_aut E_arch b_p A_scale f a m R),
                  (∀ (t : Finset G) (n_d : ℕ) (c : ℝ),
                    (1 - 4 / b_p ^ 2) * (finrank ℂ A.goodSpace : ℝ) ≤ (n_d : ℝ) →
                    (n_d : ℝ) ≤ (finrank ℂ A.goodSpace : ℝ) →
                    p22.indBound t ≤
                      (finrank ℂ A.goodSpace : ℝ) *
                        (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2)) →
                    c = (n_d : ℝ) * (A_scale - m * R + f * a * (Real.log b_p) ^ 4) →
                    Nonempty (Prop5_2CompletionOnTuple t n_d (finrank ℂ A.goodSpace : ℝ) b_p A_scale f a m R c
                      (p22.indBound t))) ∧
                  Nonempty (MultiplicityFloorAndScaleWitness 18480 d y_cut ε φ b_p f a m R))) :
    RiemannHypothesis := by
  refine rh_of_liu_18480_three_pillar_witness ?_
  intro β H0 hβ_gt hβ_lt hH0 d hd _
  obtain ⟨ε, φ, X0, hε_pos, hε_top, hε_band, hφ, hX0_ge2, hX0_pow, hw⟩ :=
    hWitness β H0 hβ_gt hβ_lt hH0 d hd
  refine ⟨ε, φ, X0, hε_pos, hε_top, hε_band, hφ, hX0_ge2, hX0_pow, ?_⟩
  intro y_cut hy_cut
  obtain ⟨G, _hG, _hFinG, X, _hNX, _hIX, _hFX, T, _hNT, _hIT, _hFT, A,
    ι_aut, E_arch, _hNE, _hIE, _hFE, b_p, A_scale, f, a, m, R,
    hD, hd_pos, hnormal, hcodim, hfirst, hmixed, hb9, hb1, hfa, p22, hp52, hmul⟩ :=
    hw y_cut hy_cut
  obtain ⟨hmul_w⟩ := hmul
  exact nonempty_parts_II_to_V_witness_of_marked_datum A hD hd_pos hnormal hcodim hfirst hmixed p22
    (fun t n_d c hlo hhi hcl hceq => Classical.choice (hp52 t n_d c hlo hhi hcl hceq))
    hmul_w hb9 hb1 hfa

end SharedTupleAndBridge

end RHAssembly.Prop22_1
