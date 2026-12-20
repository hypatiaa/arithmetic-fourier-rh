import LocalDescent37
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
namespace FVLT.Curve37.Local
open WeierstrassCurve
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
open IsUltrametricDist
theorem squareNormCompatible (ι : ℚ_[p] →+* K) (iso : ∀ a b, ‖ι a‖ ≤ ‖ι b‖ ↔ ‖a‖ ≤ ‖b‖)
    (r : K) (hr : 4*r^3-4*r+1=0) (x y : ℚ_[p]) (e : y^2+y=x^3-x) :
    ∃ z : K, ‖ι x - r‖ = ‖z‖^2 := by
  have one (x : ℚ_[p]) : ‖ι x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by simpa using iso x 1
  have hi (x : ℚ_[p]) : ‖ι x‖ < 1 ↔ ‖x‖ < 1 := by
    simp only [lt_iff_not_ge]
    simpa using not_congr (iso 1 x)
  have ge (x : ℚ_[p]) : 1 ≤ ‖ι x‖ ↔ 1 ≤ ‖x‖ := by simpa using iso 1 x
  by_cases hx : 1 < ‖x‖
  · have h : ‖r‖ < ‖ι x‖ := by
      by_contra! h
      have hx' : 1 < ‖ι x‖ := lt_of_not_ge (fun u => hx.not_ge ((one x).mp u))
      have z := (largeR r hr (hx'.trans_le h)).2
      have w := (ge _).mpr (gap hx)
      rw [map_mul,map_ofNat,norm_mul] at w
      rw [norm_mul] at z
      exact z.not_ge (w.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
    refine ⟨ι (y/x),?_⟩
    rw [dom h,← norm_pow,← map_pow]
    have j : ‖x‖ = ‖(y/x)^2‖ := by rw [norm_pow]; exact largeX e hx
    exact le_antisymm ((iso _ _).mpr j.le) ((iso _ _).mpr j.ge)
  have hx' := le_of_not_gt hx
  have hix : ‖ι x‖ ≤ 1 := (one x).mpr hx'
  by_cases h : 1 < ‖r‖
  · exact ⟨(2*r)⁻¹, by rw [norm_sub_rev, dom (hix.trans_lt h)]; exact (largeR r hr h).1⟩
  have hdr := le_of_not_gt h
  by_cases hnear : ‖ι x - r‖ < 1
  · refine ⟨2*ι y+1,integralNear hix hdr ?_ hr ?_ hnear⟩
    · simpa only [map_add,map_pow,map_sub] using congrArg ι e
    intro hy
    have hyy : ‖y‖ ≤ 1 := by
      by_contra! g
      have u := congrArg norm e
      rw [← sub_neg_eq_add,dom (by rw [norm_neg,norm_pow]; exact lt_self_pow₀ g (by decide)),norm_pow] at u
      have t : ‖x^3-x‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx'
        · rwa [norm_neg]
      rw [← u] at t
      nlinarith
    have t := deriveUnit (p:=p) ⟨x,hx'⟩ ⟨y,hyy⟩ (by apply Subtype.ext; exact e)
    change ‖2*y+1‖ < 1 → 1 ≤ ‖3*x^2-1‖ at t
    replace t := fun h => (ge _).mpr (t ((hi _).mp h))
    simp only [map_ofNat,map_add,map_sub,map_one,map_mul,map_pow] at t
    exact t hy
  · refine ⟨1,?_⟩
    rw [norm_one,one_pow]
    refine le_antisymm ?_ (le_of_not_gt hnear)
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hix (by rwa [norm_neg]))



open NumberField IsDedekindDomain WithZeroMulInt
open scoped WithZero
variable {F : Type*} [Field F] [NumberField F]
theorem atPlace (v : HeightOneSpectrum (𝓞 F)) (a : F)
    (z : v.adicCompletion F) (h : ‖FinitePlace.embedding v a‖ = ‖z‖^2) :
    ∃ n : ℤᵐ⁰, v.valuation F a = n^2 := by
  refine ⟨Valued.v z,?_⟩
  apply (toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).injective
  rw [map_pow]
  rw [FinitePlace.norm_embedding',FinitePlace.norm_def] at h
  exact NNReal.coe_injective (by simpa using h)

theorem placeSquare (v : HeightOneSpectrum (𝓞 F)) (a r : F) (hr : 4*r^3-4*r+1=0)
    (ι : ℚ_[p] →+* v.adicCompletion F)
    (compat : ∀ x y, ‖ι x‖ ≤ ‖ι y‖ ↔ ‖x‖ ≤ ‖y‖)
    (rep : ∃ b : v.adicCompletion F, FinitePlace.embedding v a = b^2 ∨
      ∃ x y : ℚ_[p], y^2+y=x^3-x ∧ FinitePlace.embedding v a =
        (ι x - FinitePlace.embedding v r)*b^2) :
    ∃ n : ℤᵐ⁰, v.valuation F a = n^2 := by
  obtain ⟨b,h|⟨x,y,e,h⟩⟩ := rep
  · exact atPlace v a b (by rw [h,norm_pow])
  have f : 4*(FinitePlace.embedding v r)^3 - 4*FinitePlace.embedding v r + 1 = 0 := by
    simpa only [map_add,map_mul,map_pow,map_sub,map_one,map_zero,map_ofNat] using
      congrArg (FinitePlace.embedding v) hr
  obtain ⟨w,hw⟩ := squareNormCompatible ι compat _ f x y e
  apply atPlace v a (w*b)
  rw [h,norm_mul,hw,norm_pow,norm_mul,mul_pow]

#print axioms placeSquare
end
end FVLT.Curve37.Local

