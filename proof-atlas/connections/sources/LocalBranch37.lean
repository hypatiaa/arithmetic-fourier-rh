import LocalValuation37
namespace FVLT.Curve37.Local
open NumberField IsDedekindDomain IsUltrametricDist
open scoped WithZero
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [NumberField F]

theorem branchDerivative (x : ℚ_[p]) (hr : 4*x^3-4*x+1=0) : ‖3*x^2-1‖ = 1 := by
  have hx : ‖x‖ ≤ 1 := le_of_not_gt (fun h => (largeR x hr h).2.not_ge (gap h))
  let y : ℚ_[p] := -1/2
  have he : y^2+y=x^3-x := by unfold y; linear_combination -hr/4
  have hy : ‖y‖ ≤ 1 := by
    by_contra! g
    have u := congrArg norm he
    rw [← sub_neg_eq_add,dom (by rw [norm_neg,norm_pow]; exact lt_self_pow₀ g (by decide)),norm_pow] at u
    have t : ‖x^3-x‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
      · rwa [norm_neg]
    rw [← u] at t
    nlinarith
  have t := deriveUnit (p:=p) ⟨x,hx⟩ ⟨y,hy⟩ (by apply Subtype.ext; exact he)
  change ‖2*y+1‖ < 1 → 1 ≤ ‖3*x^2-1‖ at t
  refine le_antisymm ?_ (t (by rw [show 2*y+1=0 by unfold y; ring,norm_zero]; exact zero_lt_one))
  rw [sub_eq_add_neg]
  refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg,norm_one]))
  rw [norm_mul,norm_pow]
  have u : ‖(3:ℚ_[p])‖ ≤ 1 := by simpa using norm_natCast_le_one ℚ_[p] 3
  exact (mul_le_of_le_one_left (sq_nonneg _) u).trans (pow_le_one₀ (norm_nonneg _) hx)

theorem placeBranch (v : HeightOneSpectrum (𝓞 F)) (a : F)
    (ι : ℚ_[p] →+* v.adicCompletion F)
    (compat : ∀ x y, ‖ι x‖ ≤ ‖ι y‖ ↔ ‖x‖ ≤ ‖y‖)
    (x : ℚ_[p]) (hr : 4*x^3-4*x+1=0)
    (b : v.adicCompletion F) (h : FinitePlace.embedding v a = ι (3*x^2-1)*b^2) :
    ∃ n : ℤᵐ⁰, v.valuation F a = n^2 := by
  have u : ‖3*x^2-1‖ = ‖(1:ℚ_[p])‖ := by rw [branchDerivative x hr,norm_one]
  have e := le_antisymm ((compat _ _).mpr u.le) ((compat _ _).mpr u.ge)
  apply atPlace v a b
  rw [h,norm_mul,e,map_one,norm_one,one_mul,norm_pow]
#print axioms branchDerivative
#print axioms placeBranch
end
end FVLT.Curve37.Local

