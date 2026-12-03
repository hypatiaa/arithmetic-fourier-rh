import LiuSpan
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Moment-to-Compression Bridge for Liu Proposition 16.2 (`LiuSpan`)

Closes the abstract Hilbert-space gap identified in `LIU_PROP5_1_SPAN_20261202/LiuSpan.lean`
and `LIU_PROP5_1_SPAN_20261202/REPORT.md`:

* `FirstMoment A b` implies the per-translate preimage compression lower bound
  `(finrank ℂ (F.comap (fullMap A g)) : ℝ) - η * (finrank ℂ X : ℝ) ≤ compressedEnergy A F g`
  for `η = 1 / (8 * b ^ 2)` and `9 ≤ b`.
* `MixedMoment A b` implies the averaged squared-energy upper bound via `C_av`, Parseval,
  and Cauchy–Schwarz.
* `selectedProjectionBounds_of_moments` applies `LiuSpan.selected_of_average` to yield
  `SelectedProjectionBounds A (1 / (8 * b ^ 2))`.
* `proposition16_2_of_moments` delivers the full §16.2 span witness (`t : Finset G`) directly
  from `FirstMoment` and `MixedMoment`.

Prepared for `saphir` (Vision seat), coordinating with Astra/Codex (`LIU_PROP5_1_SPAN_20261202`).
Zero RH or GRH assumptions.
-/

noncomputable section

namespace RHAssembly.Prop5_1.Moments

open Module LiuSpan
open scoped BigOperators

section HSIdentities

/-- Hilbert–Schmidt squared norm is invariant under taking the adjoint. -/
theorem hsSquared_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (M : E →ₗ[ℂ] F) :
    hsSquared M.adjoint = hsSquared M := by
  let b := stdOrthonormalBasis ℂ E
  let c := stdOrthonormalBasis ℂ F
  have hL : hsSquared M.adjoint = ∑ k, ∑ j, ‖inner ℂ (b j) (M.adjoint (c k))‖ ^ 2 := by
    dsimp [hsSquared]
    refine Finset.sum_congr rfl fun k _ => (b.sum_sq_norm_inner_right (M.adjoint (c k))).symm
  have hR : hsSquared M = ∑ j, ∑ k, ‖inner ℂ (c k) (M (b j))‖ ^ 2 := by
    dsimp [hsSquared]
    refine Finset.sum_congr rfl fun j _ => (c.sum_sq_norm_inner_right (M (b j))).symm
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.adjoint_inner_right, norm_inner_symm]

/-- Parseval identity for `hsSquared`: independent of the choice of orthonormal basis of `E`. -/
theorem hsSquared_eq_sum_onb
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (M : E →ₗ[ℂ] F) :
    hsSquared M = ∑ i : ι, ‖M (b i)‖ ^ 2 := by
  let c := stdOrthonormalBasis ℂ F
  calc
    hsSquared M = hsSquared M.adjoint := (hsSquared_adjoint M).symm
    _ = ∑ k, ‖M.adjoint (c k)‖ ^ 2 := rfl
    _ = ∑ k, ∑ i : ι, ‖inner ℂ (b i) (M.adjoint (c k))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => (b.sum_sq_norm_inner_right (M.adjoint (c k))).symm
    _ = ∑ i : ι, ∑ k, ‖inner ℂ (c k) (M (b i))‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [LinearMap.adjoint_inner_right, norm_inner_symm]
    _ = ∑ i : ι, ‖M (b i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => c.sum_sq_norm_inner_right (M (b i))

/-- Post-composition by a linear isometry preserves `hsSquared`. -/
theorem hsSquared_comp_linearIsometry
    {E F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (e : F →ₗᵢ[ℂ] F') (M : E →ₗ[ℂ] F) :
    hsSquared (e.toLinearMap.comp M) = hsSquared M := by
  dsimp [hsSquared]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma starProjection_inner_comm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Submodule ℂ E) (x y : E) :
    inner ℂ (U.starProjection x) y = inner ℂ x (U.starProjection y) := by
  have hx := Submodule.starProjection_inner_eq_zero (K := U) x (U.starProjection y)
    (by rw [Submodule.starProjection_apply]; exact (U.orthogonalProjectionOnto y).2)
  have hy := Submodule.starProjection_inner_eq_zero (K := U) y (U.starProjection x)
    (by rw [Submodule.starProjection_apply]; exact (U.orthogonalProjectionOnto x).2)
  rw [inner_sub_left, sub_eq_zero] at hx hy
  have hxy := congrArg (starRingEnd ℂ) hy
  rw [inner_conj_symm, inner_conj_symm] at hxy
  exact hxy.trans hx.symm

/-- Pre-composition by an orthogonal projection does not increase `hsSquared`. -/
theorem hsSquared_comp_starProjection_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (M : E →ₗ[ℂ] F) (U : Submodule ℂ E) :
    hsSquared (M.comp U.starProjection.toLinearMap) ≤ hsSquared M := by
  have hadj :
      (M.comp U.starProjection.toLinearMap).adjoint =
        U.starProjection.toLinearMap.comp M.adjoint := by
    refine ((LinearMap.eq_adjoint_iff_basis (stdOrthonormalBasis ℂ F).toBasis
      (stdOrthonormalBasis ℂ E).toBasis
      (U.starProjection.toLinearMap.comp M.adjoint)
      (M.comp U.starProjection.toLinearMap)).mpr fun k j => ?_).symm
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [starProjection_inner_comm, LinearMap.adjoint_inner_left]
  rw [← hsSquared_adjoint, hadj, ← hsSquared_adjoint M]
  dsimp [hsSquared]
  refine Finset.sum_le_sum fun k _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Submodule.norm_starProjection_apply_le U (M.adjoint (stdOrthonormalBasis ℂ F k))) 2

/-- Restricting a linear map to a submodule `S` equals `hsSquared` composed with `S.starProjection`. -/
theorem hsSquared_comp_subtype_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (L : E →ₗ[ℂ] F) (S : Submodule ℂ E) :
    hsSquared (L.comp S.subtype) = hsSquared (L.comp S.starProjection.toLinearMap) := by
  have hadj1 :
      (L.comp S.subtype).adjoint = S.orthogonalProjectionOnto.toLinearMap.comp L.adjoint := by
    refine ((LinearMap.eq_adjoint_iff_basis (stdOrthonormalBasis ℂ F).toBasis
      (stdOrthonormalBasis ℂ S).toBasis
      (S.orthogonalProjectionOnto.toLinearMap.comp L.adjoint)
      (L.comp S.subtype)).mpr fun k i => ?_).symm
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, LinearMap.adjoint_inner_left]
  have hadj2 :
      (L.comp S.starProjection.toLinearMap).adjoint = S.starProjection.toLinearMap.comp L.adjoint := by
    refine ((LinearMap.eq_adjoint_iff_basis (stdOrthonormalBasis ℂ F).toBasis
      (stdOrthonormalBasis ℂ E).toBasis
      (S.starProjection.toLinearMap.comp L.adjoint)
      (L.comp S.starProjection.toLinearMap)).mpr fun k j => ?_).symm
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [starProjection_inner_comm, LinearMap.adjoint_inner_left]
  rw [← hsSquared_adjoint (L.comp S.subtype), hadj1,
    ← hsSquared_adjoint (L.comp S.starProjection.toLinearMap), hadj2]
  dsimp [hsSquared]

theorem hsSquared_comp_subtype_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (L : E →ₗ[ℂ] F) (S : Submodule ℂ E) :
    hsSquared (L.comp S.subtype) ≤ hsSquared L := by
  rw [hsSquared_comp_subtype_eq]
  exact hsSquared_comp_starProjection_le L S

/-- Hilbert–Schmidt trace identity: for `A B : E →ₗ[ℂ] F`, summing
`inner ℂ (A.adjoint (A (b j))) (B.adjoint (B (b j)))` over an orthonormal basis `b` of `E`
equals `(hsSquared (B.comp A.adjoint) : ℂ)`. -/
theorem sum_inner_adjoint_self_eq_hsSquared
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (A B : E →ₗ[ℂ] F) :
    (∑ j, inner ℂ (A.adjoint (A (stdOrthonormalBasis ℂ E j)))
      (B.adjoint (B (stdOrthonormalBasis ℂ E j)))) =
        ((hsSquared (B.comp A.adjoint) : ℝ) : ℂ) := by
  let b := stdOrthonormalBasis ℂ E
  let c := stdOrthonormalBasis ℂ F
  have step1 :
      (∑ j, inner ℂ (A.adjoint (A (b j))) (B.adjoint (B (b j)))) =
        ∑ j, ∑ k, inner ℂ (A (b j)) (c k) * inner ℂ (c k) (A (B.adjoint (B (b j)))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.adjoint_inner_left]
    exact (c.sum_inner_mul_inner (A (b j)) (A (B.adjoint (B (b j))))).symm
  have step2 :
      (∑ j, ∑ k, inner ℂ (A (b j)) (c k) * inner ℂ (c k) (A (B.adjoint (B (b j))))) =
        ∑ k, ∑ j, inner ℂ (b j) (A.adjoint (c k)) * inner ℂ (B (A.adjoint (c k))) (B (b j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.adjoint_inner_right A (b j) (c k),
      ← LinearMap.adjoint_inner_left A (B.adjoint (B (b j))) (c k),
      ← LinearMap.adjoint_inner_right B (A.adjoint (c k)) (B (b j))]
  have step3 :
      (∑ k, ∑ j, inner ℂ (b j) (A.adjoint (c k)) * inner ℂ (B (A.adjoint (c k))) (B (b j))) =
        ∑ k, inner ℂ (B (A.adjoint (c k))) (B (A.adjoint (c k))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : ∀ j, inner ℂ (b j) (A.adjoint (c k)) * inner ℂ (B (A.adjoint (c k))) (B (b j)) =
        inner ℂ (B.adjoint (B (A.adjoint (c k)))) (b j) * inner ℂ (b j) (A.adjoint (c k)) := by
      intro j
      rw [LinearMap.adjoint_inner_left B, mul_comm]
    simp_rw [h4]
    rw [b.sum_inner_mul_inner, LinearMap.adjoint_inner_left]
  rw [step1, step2, step3]
  dsimp [hsSquared, c]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

end HSIdentities

section Moments

private noncomputable def actOnGood
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    (A : MarkedPeterssonDatum G X T) (g : G) :
    A.goodSpace →ₗᵢ[ℂ] A.goodSpace where
  toFun v := ⟨A.act g (v : T), A.good_invariant g (v : T) v.2⟩
  map_add' x y := Subtype.ext (map_add (A.act g) (x : T) (y : T))
  map_smul' c x := Subtype.ext (map_smul (A.act g) c (x : T))
  norm_map' x := (A.act g).norm_map (x : T)

private lemma actOnGood_surjective
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) (g : G) :
    Function.Surjective (actOnGood A g) :=
  LinearMap.injective_iff_surjective.mp (actOnGood A g).injective

private lemma symm_act_mem_good
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) (g : G) (v : T)
    (hv : v ∈ A.goodSpace) :
    (A.act g).symm v ∈ A.goodSpace := by
  obtain ⟨u, hu⟩ := actOnGood_surjective A g ⟨v, hv⟩
  have heq : A.act g (u : T) = v := congrArg Subtype.val hu
  have hinv : (u : T) = (A.act g).symm v := ((A.act g).symm_apply_eq.mpr heq.symm).symm
  rw [← hinv]
  exact u.2

private lemma act_symm_eq_act_inv
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    (A : MarkedPeterssonDatum G X T) (g : G) (v : T) :
    (A.act g).symm v = A.act g⁻¹ v := by
  apply (A.act g).symm_apply_eq.mpr
  calc
    v = A.act 1 v := (A.act_one v).symm
    _ = A.act (g * g⁻¹) v := by simp
    _ = A.act g (A.act g⁻¹ v) := A.act_mul g g⁻¹ v

private lemma orthogonalProjectionOnto_act
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) (g : G) (y : T) :
    A.goodSpace.orthogonalProjectionOnto (A.act g y) =
      actOnGood A g (A.goodSpace.orthogonalProjectionOnto y) := by
  apply Subtype.ext
  rw [← Submodule.starProjection_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((actOnGood A g (A.goodSpace.orthogonalProjectionOnto y)).2) fun w hw => ?_
  have hwinv : (A.act g).symm w ∈ A.goodSpace := symm_act_mem_good A g w hw
  change inner ℂ (A.act g y - A.act g (A.goodSpace.orthogonalProjectionOnto y : T)) w = 0
  rw [← map_sub, ← (A.act g).apply_symm_apply w, (A.act g).inner_map_map]
  rw [← Submodule.starProjection_apply]
  exact Submodule.starProjection_inner_eq_zero y _ hwinv

private lemma fullMap_eq_actOnGood_comp
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) (g : G) :
    fullMap A g =
      (actOnGood A g).toLinearMap.comp
        (A.goodSpace.orthogonalProjectionOnto.toLinearMap.comp A.petersson) := by
  refine LinearMap.ext fun x => ?_
  simpa only [fullMap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry] using
      orthogonalProjectionOnto_act A g (A.petersson x)

/-- `FirstMoment A b` supplies the per-translate lower bound in `SelectedProjectionBounds`
for `η = 1 / (8 * b ^ 2)` whenever `9 ≤ b`. -/
theorem compressedEnergy_lower_of_firstMoment
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) {b : ℝ}
    (hb : 9 ≤ b) (hfirst : FirstMoment A b)
    (F : Submodule ℂ A.goodSpace) (g : G) :
    (finrank ℂ (F.comap (fullMap A g)) : ℝ) -
        (1 / (8 * b ^ 2)) * (finrank ℂ X : ℝ) ≤
      compressedEnergy A F g := by
  let U : Submodule ℂ X := F.comap (fullMap A g)
  have hcomp_eq :
      (F.starProjection.toLinearMap.comp (fullMap A g)).comp U.starProjection.toLinearMap =
        (fullMap A g).comp U.starProjection.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    have hmem : fullMap A g (U.starProjection x) ∈ F := by
      rw [Submodule.starProjection_apply]
      exact (U.orthogonalProjectionOnto x).2
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  have hle1 :
      hsSquared ((fullMap A g).comp U.starProjection.toLinearMap) ≤ compressedEnergy A F g := by
    rw [← hcomp_eq]
    exact hsSquared_comp_starProjection_le (F.starProjection.toLinearMap.comp (fullMap A g)) U
  have h_eq :
      (fullMap A g).comp U.starProjection.toLinearMap =
        (actOnGood A g).toLinearMap.comp
          ((A.goodSpace.orthogonalProjectionOnto.toLinearMap.comp A.petersson).comp
            U.starProjection.toLinearMap) := by
    refine LinearMap.ext fun x => ?_
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
      LinearMap.congr_fun (fullMap_eq_actOnGood_comp A g) (U.starProjection x)
  have hisom :
      hsSquared ((fullMap A g).comp U.starProjection.toLinearMap) =
        hsSquared ((A.goodSpace.orthogonalProjectionOnto.toLinearMap.comp A.petersson).comp
          U.starProjection.toLinearMap) := by
    rw [h_eq]
    exact hsSquared_comp_linearIsometry (actOnGood A g) _
  have hfm := hfirst U
  have hbpos : 0 < b := by linarith
  have hb2 : 40 ≤ b ^ 2 := by nlinarith
  have h5_le : 5 * b ^ (-4 : ℤ) ≤ 1 / (8 * b ^ 2) := by
    rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (b : ℝ) ^ (4 : ℕ) = (b ^ 2) * (b ^ 2) := by ring
    have hmul : 40 * b ^ 2 ≤ b ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg b)
    linarith
  have hd_nn : 0 ≤ (finrank ℂ X : ℝ) := Nat.cast_nonneg _
  linarith [hle1, hisom, hfm, mul_le_mul_of_nonneg_right h5_le hd_nn]

/-- Expresses `compressedEnergy A F g` as the Hilbert–Schmidt norm of `P* ∘ U_g⁻¹` on `F`. -/
theorem compressedEnergy_eq_sum_adjoint
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T)
    (F : Submodule ℂ A.goodSpace) (g : G) :
    compressedEnergy A F g =
      ∑ i, ‖A.petersson.adjoint (A.act g⁻¹ (((stdOrthonormalBasis ℂ F i : F) : A.goodSpace) : T))‖ ^ 2 := by
  have hadj_full :
      (fullMap A g).adjoint =
        A.petersson.adjoint.comp
          ((A.act g⁻¹).toLinearIsometry.toLinearMap.comp A.goodSpace.subtype) := by
    refine ((LinearMap.eq_adjoint_iff_basis (stdOrthonormalBasis ℂ A.goodSpace).toBasis
      (stdOrthonormalBasis ℂ X).toBasis
      (A.petersson.adjoint.comp
        ((A.act g⁻¹).toLinearIsometry.toLinearMap.comp A.goodSpace.subtype))
      (fullMap A g)).mpr fun k j => ?_).symm
    simp only [fullMap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toLinearMap, Submodule.coe_subtype]
    rw [LinearMap.adjoint_inner_left A.petersson]
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [← act_symm_eq_act_inv A g ((stdOrthonormalBasis ℂ A.goodSpace k : A.goodSpace) : T)]
    have hconj := (A.act g).inner_map_map
      ((A.act g).symm ((stdOrthonormalBasis ℂ A.goodSpace k : A.goodSpace) : T))
      (A.petersson (stdOrthonormalBasis ℂ X j))
    rw [(A.act g).apply_symm_apply] at hconj
    exact hconj.symm
  have hadj_proj :
      (F.starProjection.toLinearMap.comp (fullMap A g)).adjoint =
        (fullMap A g).adjoint.comp F.starProjection.toLinearMap := by
    refine ((LinearMap.eq_adjoint_iff_basis (stdOrthonormalBasis ℂ A.goodSpace).toBasis
      (stdOrthonormalBasis ℂ X).toBasis
      ((fullMap A g).adjoint.comp F.starProjection.toLinearMap)
      (F.starProjection.toLinearMap.comp (fullMap A g))).mpr fun k j => ?_).symm
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [LinearMap.adjoint_inner_left, starProjection_inner_comm]
  rw [show compressedEnergy A F g =
      hsSquared (F.starProjection.toLinearMap.comp (fullMap A g)) from rfl,
    ← hsSquared_adjoint, hadj_proj, ← hsSquared_comp_subtype_eq (fullMap A g).adjoint F]
  dsimp [hsSquared]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.comp_apply, hadj_full, Submodule.coe_subtype,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toLinearMap]

/-- `MixedMoment A b` implies the averaged squared-energy upper bound in `SelectedProjectionBounds`
for `η = 1 / (8 * b ^ 2)` whenever `9 ≤ b`. -/
theorem avg_compressedEnergy_sq_le_of_mixedMoment
    {G X T : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) {b : ℝ} (hb : 9 ≤ b) (hmixed : MixedMoment A b)
    (F : Submodule ℂ A.goodSpace) :
    ((∑ g : G, compressedEnergy A F g) / (Fintype.card G : ℝ)) ^ 2 ≤
      ((finrank ℂ F : ℝ) / (finrank ℂ A.goodSpace : ℝ)) *
        (1 + 1 / (8 * b ^ 2)) * (finrank ℂ X : ℝ) ^ 2 := by
  by_cases hD0 : finrank ℂ A.goodSpace = 0
  · have hF0 : finrank ℂ F = 0 := Nat.le_zero.mp (F.finrank_le.trans hD0.le)
    have hFbot : F = ⊥ := Submodule.finrank_eq_zero.mp hF0
    have hzero : ∀ g, compressedEnergy A F g = 0 := by
      intro g
      dsimp [compressedEnergy, hsSquared]
      simp [hFbot]
    simp [hzero, hD0, hF0]
  have hD_pos_nat : 0 < finrank ℂ A.goodSpace := Nat.pos_of_ne_zero hD0
  let cardG : ℝ := (Fintype.card G : ℝ)
  have hcardG_pos : 0 < cardG := Nat.cast_pos.mpr Fintype.card_pos
  let B_g (g : G) : T →ₗ[ℂ] X :=
    A.petersson.adjoint.comp (A.act g⁻¹).toLinearIsometry.toLinearMap
  let M_g (g : G) : T →ₗ[ℂ] T := (B_g g).adjoint.comp (B_g g)
  let C_av : T →ₗ[ℂ] T := ((cardG : ℂ)⁻¹) • ∑ g : G, M_g g
  let bF := stdOrthonormalBasis ℂ F
  let v (i : Fin (finrank ℂ F)) : T := (((bF i : F) : A.goodSpace) : T)
  have hv_norm : ∀ i, ‖v i‖ = 1 := fun i => by
    change ‖bF i‖ = 1
    exact bF.orthonormal.1 i
  have hBadj : ∀ g, (B_g g).adjoint = (A.act g).toLinearIsometry.toLinearMap.comp A.petersson := by
    intro g
    refine ((LinearMap.eq_adjoint_iff_basis (stdOrthonormalBasis ℂ X).toBasis
      (stdOrthonormalBasis ℂ T).toBasis
      ((A.act g).toLinearIsometry.toLinearMap.comp A.petersson)
      (B_g g)).mpr fun j k => ?_).symm
    simp only [B_g, LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toLinearMap]
    rw [LinearMap.adjoint_inner_right A.petersson, ← act_symm_eq_act_inv A g]
    have hconj := (A.act g).inner_map_map (A.petersson (stdOrthonormalBasis ℂ X j))
      ((A.act g).symm (stdOrthonormalBasis ℂ T k))
    rw [(A.act g).apply_symm_apply] at hconj
    exact hconj
  have havg_eq :
      (∑ g : G, compressedEnergy A F g) / cardG = ∑ i, (inner ℂ (v i) (C_av (v i))).re := by
    have hterm : ∀ g i,
        ‖B_g g (v i)‖ ^ 2 = (inner ℂ (v i) (M_g g (v i))).re := by
      intro g i
      change ‖B_g g (v i)‖ ^ 2 = (inner ℂ (v i) ((B_g g).adjoint (B_g g (v i)))).re
      rw [LinearMap.adjoint_inner_right]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (B_g g (v i))).symm
    calc
      (∑ g : G, compressedEnergy A F g) / cardG
          = (∑ g : G, ∑ i, ‖B_g g (v i)‖ ^ 2) / cardG := by
              congr 1
              refine Finset.sum_congr rfl fun g _ => compressedEnergy_eq_sum_adjoint A F g
      _ = (∑ i, ∑ g : G, (inner ℂ (v i) (M_g g (v i))).re) / cardG := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => hterm g i
      _ = ∑ i, (inner ℂ (v i) (C_av (v i))).re := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [C_av]
            simp only [LinearMap.sum_apply, inner_smul_right, inner_sum,
              ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
            ring
  have havg_sq_le :
      ((∑ g : G, compressedEnergy A F g) / cardG) ^ 2 ≤
        (finrank ℂ F : ℝ) * ∑ i, ‖C_av (v i)‖ ^ 2 := by
    rw [havg_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (finrank ℂ F)))
      (fun _ => (1 : ℝ)) (fun i => (inner ℂ (v i) (C_av (v i))).re)
    have h1 : (∑ _ : Fin (finrank ℂ F), (1 : ℝ) ^ 2) = (finrank ℂ F : ℝ) := by simp
    have h2 : ∑ i, ((inner ℂ (v i) (C_av (v i))).re) ^ 2 ≤ ∑ i, ‖C_av (v i)‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hre : |(inner ℂ (v i) (C_av (v i))).re| ≤ ‖C_av (v i)‖ := by
        calc
          |(inner ℂ (v i) (C_av (v i))).re| ≤ ‖inner ℂ (v i) (C_av (v i))‖ :=
            Complex.abs_re_le_norm _
          _ ≤ ‖v i‖ * ‖C_av (v i)‖ := norm_inner_le_norm _ _
          _ = ‖C_av (v i)‖ := by rw [hv_norm i, one_mul]
      calc
        ((inner ℂ (v i) (C_av (v i))).re) ^ 2 = |(inner ℂ (v i) (C_av (v i))).re| ^ 2 :=
          (sq_abs _).symm
        _ ≤ ‖C_av (v i)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre 2
    calc
      (∑ i, (inner ℂ (v i) (C_av (v i))).re) ^ 2
          = (∑ i, (1 : ℝ) * (inner ℂ (v i) (C_av (v i))).re) ^ 2 := by simp
      _ ≤ (∑ _ : Fin (finrank ℂ F), (1 : ℝ) ^ 2) *
            ∑ i, ((inner ℂ (v i) (C_av (v i))).re) ^ 2 := hcs
      _ ≤ (finrank ℂ F : ℝ) * ∑ i, ‖C_av (v i)‖ ^ 2 := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hincl_le : (∑ i, ‖C_av (v i)‖ ^ 2) ≤ hsSquared C_av := by
    have hleF := hsSquared_comp_subtype_le (C_av.comp A.goodSpace.subtype) F
    have hleG := hsSquared_comp_subtype_le C_av A.goodSpace
    refine le_trans ?_ (hleF.trans hleG)
    dsimp only [hsSquared, LinearMap.comp_apply, Submodule.coe_subtype]
    exact le_rfl
  have hs_Cav :
      hsSquared C_av =
        (∑ k : G, hsSquared (A.petersson.adjoint.comp
          ((A.act k).toLinearIsometry.toLinearMap.comp A.petersson))) / cardG := by
    let bT := stdOrthonormalBasis ℂ T
    have hC_sum : ∀ j, C_av (bT j) = ((cardG : ℂ)⁻¹) • ∑ g : G, M_g g (bT j) := fun j => by
      dsimp [C_av]
      simp [LinearMap.sum_apply]
    have hnorm_sum : ∀ j,
        ‖C_av (bT j)‖ ^ 2 =
          cardG⁻¹ ^ 2 * ∑ g : G, ∑ h : G, (inner ℂ (M_g g (bT j)) (M_g h (bT j))).re := by
      intro j
      rw [hC_sum j, ← Complex.ofReal_inv, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.mpr hcardG_pos.le), mul_pow]
      congr 1
      have hsq : ‖∑ g : G, M_g g (bT j)‖ ^ 2 =
          (inner ℂ (∑ g : G, M_g g (bT j)) (∑ h : G, M_g h (bT j))).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (∑ g : G, M_g g (bT j))).symm
      rw [hsq]
      simp_rw [sum_inner, inner_sum, Complex.re_sum]
    have hsum_j :
        hsSquared C_av =
          cardG⁻¹ ^ 2 * ∑ g : G, ∑ h : G,
            (∑ j, inner ℂ ((B_g g).adjoint (B_g g (bT j))) ((B_g h).adjoint (B_g h (bT j)))).re := by
      dsimp [hsSquared]
      change (∑ j, ‖C_av (bT j)‖ ^ 2) = _
      simp_rw [hnorm_sum]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      exact (Complex.re_sum _ _).symm
    have hpair : ∀ g h : G,
        (∑ j, inner ℂ ((B_g g).adjoint (B_g g (bT j))) ((B_g h).adjoint (B_g h (bT j)))).re =
          hsSquared (A.petersson.adjoint.comp
            ((A.act (h⁻¹ * g)).toLinearIsometry.toLinearMap.comp A.petersson)) := by
      intro g h
      rw [sum_inner_adjoint_self_eq_hsSquared (B_g g) (B_g h)]
      have hcomp_eq :
          (B_g h).comp (B_g g).adjoint =
            A.petersson.adjoint.comp ((A.act (h⁻¹ * g)).toLinearIsometry.toLinearMap.comp A.petersson) := by
        ext x
        simp only [B_g, hBadj, LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometry.coe_toLinearMap]
        rw [A.act_mul h⁻¹ g]
      rw [hcomp_eq]
      simp
    rw [hsum_j]
    simp_rw [hpair]
    have hreindex : ∀ h : G,
        ∑ g : G, hsSquared (A.petersson.adjoint.comp
          ((A.act (h⁻¹ * g)).toLinearIsometry.toLinearMap.comp A.petersson)) =
          ∑ k : G, hsSquared (A.petersson.adjoint.comp
            ((A.act k).toLinearIsometry.toLinearMap.comp A.petersson)) := by
      intro h
      exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun k : G =>
        hsSquared (A.petersson.adjoint.comp
          ((A.act k).toLinearIsometry.toLinearMap.comp A.petersson)))
    have hswap :
        ∑ g : G, ∑ h : G, hsSquared (A.petersson.adjoint.comp
          ((A.act (h⁻¹ * g)).toLinearIsometry.toLinearMap.comp A.petersson)) =
          ∑ h : G, ∑ g : G, hsSquared (A.petersson.adjoint.comp
            ((A.act (h⁻¹ * g)).toLinearIsometry.toLinearMap.comp A.petersson)) :=
      Finset.sum_comm
    rw [hswap]
    simp_rw [hreindex]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change cardG⁻¹ ^ 2 * (cardG * _) = _ / cardG
    rw [div_eq_mul_inv]
    field_simp [hcardG_pos.ne']
  have hD_pos : 0 < (finrank ℂ A.goodSpace : ℝ) := by exact_mod_cast hD_pos_nat
  have hbound_Cav :
      (finrank ℂ F : ℝ) * hsSquared C_av ≤
        ((finrank ℂ F : ℝ) / (finrank ℂ A.goodSpace : ℝ)) *
          ((1 + 9 * b ^ (-4 : ℤ)) * (finrank ℂ X : ℝ) ^ 2) := by
    rw [hs_Cav]
    have hmul := mul_le_mul_of_nonneg_left hmixed
      (show 0 ≤ (finrank ℂ F : ℝ) / (finrank ℂ A.goodSpace : ℝ) by positivity)
    have heq :
        ((finrank ℂ F : ℝ) / (finrank ℂ A.goodSpace : ℝ)) *
            ((finrank ℂ A.goodSpace : ℝ) *
              ((∑ g : G, hsSquared (A.petersson.adjoint.comp
                ((A.act g).toLinearIsometry.toLinearMap.comp A.petersson))) / cardG)) =
          (finrank ℂ F : ℝ) *
            ((∑ g : G, hsSquared (A.petersson.adjoint.comp
              ((A.act g).toLinearIsometry.toLinearMap.comp A.petersson))) / cardG) := by
      field_simp [hD_pos.ne']
    linarith
  have h9_le : 9 * b ^ (-4 : ℤ) ≤ 1 / (8 * b ^ 2) := by
    have hbpos : 0 < b := by linarith
    have hb2 : 72 ≤ b ^ 2 := by nlinarith
    rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (b : ℝ) ^ (4 : ℕ) = (b ^ 2) * (b ^ 2) := by ring
    have hmul : 72 * b ^ 2 ≤ b ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg b)
    linarith
  have hfin_nonneg :
      0 ≤ ((finrank ℂ F : ℝ) / (finrank ℂ A.goodSpace : ℝ)) * (finrank ℂ X : ℝ) ^ 2 := by
    positivity
  have hstep1 := havg_sq_le.trans (mul_le_mul_of_nonneg_left hincl_le (Nat.cast_nonneg _))
  have hstep2 := hstep1.trans hbound_Cav
  have hstep3 :
      ((finrank ℂ F : ℝ) / (finrank ℂ A.goodSpace : ℝ)) *
          ((1 + 9 * b ^ (-4 : ℤ)) * (finrank ℂ X : ℝ) ^ 2) ≤
        ((finrank ℂ F : ℝ) / (finrank ℂ A.goodSpace : ℝ)) *
          (1 + 1 / (8 * b ^ 2)) * (finrank ℂ X : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (add_le_add_left h9_le 1) hfin_nonneg
    linarith
  exact hstep2.trans hstep3

/-- **Abstract Moment-to-Compression Closure:** `FirstMoment A b` and `MixedMoment A b`
together imply `SelectedProjectionBounds A (1 / (8 * b ^ 2))` via `LiuSpan.selected_of_average`. -/
theorem selectedProjectionBounds_of_moments
    {G X T : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) {b : ℝ} (hb : 9 ≤ b)
    (hfirst : FirstMoment A b) (hmixed : MixedMoment A b) :
    SelectedProjectionBounds A (1 / (8 * b ^ 2)) :=
  selected_of_average A
    (fun F g => compressedEnergy_lower_of_firstMoment A hb hfirst F g)
    (fun F => avg_compressedEnergy_sq_le_of_mixedMoment A hb hmixed F)

/-- **Full Moment-to-Span Closure for Liu §16.2 (`Proposition 16.2`):**
Combines `selectedProjectionBounds_of_moments` with Astra's `LiuSpan.proposition16_2_on_marked_datum`
so `FirstMoment A b`, `MixedMoment A b`, `MarkedNormalization A`, and the §6 codimension bound
produce the exact translate set `t : Finset G` with `(1 - 4/b^2) D` span on `A.ramifiedSource`. -/
theorem proposition16_2_of_moments
    {G X T : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) {b : ℝ} (hb : 9 ≤ b)
    (hD : 0 < (finrank ℂ A.goodSpace : ℝ)) (hd : 0 < (finrank ℂ X : ℝ))
    (hnormal : MarkedNormalization A)
    (hcodim : (finrank ℂ X : ℝ) - (finrank ℂ A.ramifiedSource : ℝ) ≤
      b ^ (-8 : ℤ) * (finrank ℂ X : ℝ))
    (hfirst : FirstMoment A b) (hmixed : MixedMoment A b) :
    ∃ t : Finset G,
      (t.card : ℝ) * (finrank ℂ A.ramifiedSource : ℝ) ≤
        5 * (finrank ℂ A.goodSpace : ℝ) * Real.log (1 + 2 * b ^ 2) ∧
      (1 - 4 / b ^ 2) * (finrank ℂ A.goodSpace : ℝ) ≤
        (finrank ℂ (translatedSpan A.marked A.ramifiedSource t) : ℝ) :=
  proposition16_2_on_marked_datum A hb hD hd hnormal hcodim
    (selectedProjectionBounds_of_moments A hb hfirst hmixed)

end Moments

end RHAssembly.Prop5_1.Moments
