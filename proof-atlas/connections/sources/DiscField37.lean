import CubicField37
import Principal37
open NumberField NumberField.InfinitePlace
namespace FVLT.Curve37.Two
noncomputable section
set_option maxHeartbeats 2400000
def theta : 𝓞 K37 := ⟨2*r37, g37,gMonic,by
  norm_num [g37]
  linear_combination 2*root37⟩
def s37 : Fin 3 → K37 →+* ℝ :=
  ![(emb37 low rootSpec.1).choose,(emb37 mid rootSpec.2.1).choose,K37.val.toRingHom]
theorem vals : ∀ i : Fin 3, s37 i r37 = ![low,mid,high] i := by
  intro i
  fin_cases i
  · exact (emb37 low rootSpec.1).choose_spec
  · exact (emb37 mid rootSpec.2.1).choose_spec
  · rfl
def c37map (i : Fin 3) := Complex.ofRealHom.comp (s37 i)
theorem c37inj : Function.Injective c37map := by
  intro i j he
  have h := DFunLike.congr_fun he r37
  simp only [c37map,RingHom.comp_apply,vals,Complex.ofRealHom_eq_coe,Complex.ofReal_inj] at h
  fin_cases i <;> fin_cases j <;> simp at * <;> linarith [lm37,mh37]
theorem total37 : nrComplexPlaces K37 = 0 := by
  classical
  let g : Fin 3 → { φ : K37 →+* ℂ // ComplexEmbedding.IsReal φ } :=
    fun i => ⟨c37map i, by
      rw [ComplexEmbedding.isReal_iff]
      ext x
      change starRingEnd ℂ (↑(s37 i x)) = ↑(s37 i x)
      simp⟩
  have h : 3 ≤ nrRealPlaces K37 := by
    rw [← card_real_embeddings, ← Fintype.card_fin 3]
    exact Fintype.card_le_of_injective g (fun _ _ e => c37inj (congrArg Subtype.val e))
  have h' := card_add_two_mul_card_eq_rank K37
  rw [degree37] at h'
  omega
def places : Fin 3 ≃ (K37 →ₐ[ℚ] ℂ) := by
  let f := fun i => (c37map i).toRatAlgHom
  have hi : Function.Injective f := fun _ _ e => c37inj (congrArg AlgHom.toRingHom e)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rw [AlgHom.card,degree37,Fintype.card_fin]⟩)
theorem places_val (i : Fin 3) : places i (theta:K37) = ↑(2 * ![low,mid,high] i) := by
  change Complex.ofReal (s37 i (2*r37)) = _
  rw [map_mul,map_ofNat,vals]
theorem product37 : 2*low*(2*mid)*(2*high) = -2 := by
  have h := cubicFactors 0
  unfold cubic at h
  linarith
theorem norm37 : Algebra.norm ℤ theta = -2 := by
  suffices h : (algebraMap ℚ ℂ) (Algebra.norm ℚ (theta:K37)) = -2 by
    rw [← Algebra.coe_norm_int] at h
    change (((Algebra.norm ℤ theta : ℤ) : ℚ):ℂ) = -2 at h
    exact_mod_cast h
  rw [Algebra.norm_eq_prod_embeddings,← Equiv.prod_comp places,Fin.prod_univ_three]
  simp only [places_val,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact_mod_cast product37

theorem vand37 (a b c : ℝ) (h : a+b+c=0) (j : a*b+b*c+c*a= -4)
    (k : a*b*c= -2) :
    (b*c^2-c*b^2-(a*c^2-c*a^2)+(a*b^2-b*a^2))^2=148 := by
  calc
    _ = (a+b+c)^2*(a*b+b*c+c*a)^2-4*(a*b+b*c+c*a)^3-4*(a+b+c)^3*(a*b*c)
      -27*(a*b*c)^2+18*(a+b+c)*(a*b+b*c+c*a)*(a*b*c) := by ring
    _ = _ := by rw [h,j,k]; norm_num

def pow37 (i : Fin 3) : K37 := (theta : K37)^i.val
theorem disc37 : Algebra.discr ℚ pow37 = 148 := by
  have ht := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ pow37 places
  have h1 := cubicFactors 1
  have h2 := cubicFactors (-1)
  unfold cubic at h1 h2
  have u := vand37 (2*low) (2*mid) (2*high) (by linarith [product37]) (by linarith [product37]) product37
  apply (algebraMap ℚ ℂ).injective
  rw [ht, Matrix.det_fin_three]
  simp [Algebra.embeddingsMatrixReindex,Algebra.embeddingsMatrix,pow37,places_val]
  have w := congrArg Complex.ofReal u
  push_cast at w
  convert w using 1; ring
theorem bound37 : |NumberField.discr K37| ≤ 148 := by
  classical
  let b := integralBasis K37
  let e := Fintype.equivOfCardEq (show Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K37)) = Fintype.card (Fin 3) by
    rw [← Module.finrank_eq_card_basis b, degree37,Fintype.card_fin])
  let B := b.reindex e
  let M := B.toMatrix pow37
  have hint : IsIntegral ℤ M.det := by
    apply IsIntegral.det
    intro i j
    rw [show M = B.toMatrix pow37 from rfl, Module.Basis.toMatrix_apply]
    change IsIntegral ℤ (b.repr (pow37 j) (e.symm i))
    have eq : pow37 j = algebraMap (𝓞 K37) K37 (theta^j.val) := by rw [map_pow]; rfl
    rw [eq,integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have h := Algebra.discr_of_matrix_vecMul B M
  rw [show Matrix.vecMul (⇑B) (M.map ⇑(algebraMap ℚ K37)) = pow37 from B.toMatrix_map_vecMul pow37,
    disc37,← hz] at h
  have hb : Algebra.discr ℚ B = ↑(NumberField.discr K37) := by
    rw [coe_discr]
    simpa only [B,b,Module.Basis.coe_reindex] using Algebra.discr_reindex ℚ b e
  rw [hb,algebraMap_int_eq,Int.coe_castRingHom] at h
  change (148:ℚ) = (z:ℚ)^2 * (NumberField.discr K37 : ℚ) at h
  have hdiv : NumberField.discr K37 ∣ 148 := ⟨z^2,by rw [mul_comm]; exact_mod_cast h⟩
  simpa using Int.le_of_dvd (by decide : (0:ℤ)<148) ((show |NumberField.discr K37| ∣ (148:ℤ) by simpa using hdiv))
theorem cubicPID : IsPrincipalIdealRing (𝓞 K37) := by
  apply principal37 degree37 total37 bound37 theta norm37
  change (2*r37)^3 - 4*(2*r37)+2=0
  linear_combination 2*root37
#print axioms cubicPID
end
end FVLT.Curve37.Two
