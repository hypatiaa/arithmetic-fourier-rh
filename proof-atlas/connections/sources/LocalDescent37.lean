import RealCover37
namespace FVLT.Curve37.Local
open WeierstrassCurve
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

open IsUltrametricDist
theorem dom {a b : K} (h : ‖b‖ < ‖a‖) : ‖a-b‖ = ‖a‖ := by
  have t := norm_add_le_max (a-b) b
  rw [sub_add_cancel] at t
  exact le_antisymm (by simpa [sub_eq_add_neg,max_eq_left h.le] using norm_add_le_max a (-b))
    ((le_max_iff.mp t).resolve_right (not_le.mpr h))

theorem cube {a : K} (ha : 1 < ‖a‖) : ‖a^3-a‖ = ‖a‖^3 := by
  rw [dom, norm_pow]
  rw [norm_pow]
  exact lt_self_pow₀ ha (by decide)

theorem largeX {x y : ℚ_[p]} (h : y^2+y=x^3-x) (hx : 1 < ‖x‖) :
    ‖x‖ = ‖y/x‖^2 := by
  have hy := (largeY x y h (fun hh => hx.not_ge hh.1)).1
  have e := congrArg norm h
  rw [cube hx,← sub_neg_eq_add,dom,norm_pow] at e
  · rw [norm_div,div_pow,e]
    field_simp
  · rw [norm_neg,norm_pow]
    exact lt_self_pow₀ hy (by decide)

theorem largeR (r : K) (hr : 4*r^3-4*r+1=0) (h : 1 < ‖r‖) :
    ‖r‖ = ‖(2*r)⁻¹‖^2 ∧ ‖2*r‖ < 1 := by
  have eq : (2:K)^2*(r^3-r) = -1 := by linear_combination hr
  have e := congrArg norm eq
  rw [norm_mul, norm_pow, cube h, norm_neg,norm_one] at e
  have w : ‖2*r‖^2*‖r‖ = 1 := by rw [norm_mul]; convert e using 1; ring
  have hn : ‖2*r‖ ≠ 0 := by intro hz; simp [hz] at w
  constructor
  · rw [norm_inv,inv_pow,← one_div,eq_div_iff (pow_ne_zero _ hn),mul_comm]; exact w
  · by_contra! he
    nlinarith [mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hn)]

theorem gap {x : ℚ_[p]} (hx : 1 < ‖x‖) : 1 ≤ ‖2*x‖ := by
  rw [norm_mul]
  by_cases ht : ‖(2 : ℚ_[p])‖ < 1
  · have hp : p=2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
      (Padic.norm_natCast_lt_one_iff.mp (by simpa using ht))
    subst p
    have t := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (x⁻¹) 0).mp
      (by rw [norm_inv,zpow_zero]; exact inv_lt_one_of_one_lt₀ hx)
    rw [norm_inv] at t
    have e : ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ := by simpa using (Padic.norm_p (p:=2))
    rw [e]
    norm_num at t
    simpa [one_div] using (inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖x‖)).mp t
  · exact one_le_mul_of_one_le_of_one_le (le_of_not_gt ht) hx.le

theorem deriveUnit (x y : ℤ_[p]) (h : y^2+y=x^3-x)
    (hs : ‖(2:ℚ_[p])*y+1‖ < 1) : 1 ≤ ‖(3:ℚ_[p])*x^2-1‖ := by
  by_contra! hbad
  have e := smooth p x y h
  rw [Affine.nonsingular_iff] at e
  have h1 := padicSmall (2*y+1) (by push_cast; exact hs)
  have h2 := padicSmall (3*x^2-1) (by push_cast; exact hbad)
  simp [curve] at e
  simp only [map_add,map_mul,map_ofNat,map_one,map_sub,map_pow] at h1 h2
  rcases e.2 with hx | hy
  · exact hx (by linear_combination -h2)
  · exact hy (by linear_combination h1)

theorem integralNear {x y r : K} (hx : ‖x‖ ≤ 1) (hr : ‖r‖ ≤ 1)
    (e : y^2+y=x^3-x) (f : 4*r^3-4*r+1=0)
    (sm : ‖2*y+1‖ < 1 → 1 ≤ ‖3*x^2-1‖)
    (near : ‖x-r‖ < 1) : ‖x-r‖ = ‖2*y+1‖^2 := by
  have t : ‖(2:K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have u : ‖(2:K)‖^2 = 1 := by
    have a := congrArg norm (show (2:K)^2*(r^3-r) = -1 by linear_combination f)
    rw [norm_mul,norm_pow,norm_neg,norm_one] at a
    have b : ‖r^3-r‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr
      · rwa [norm_neg]
    exact le_antisymm (pow_le_one₀ (norm_nonneg _) t)
      (by simpa [a] using mul_le_mul_of_nonneg_left b (sq_nonneg ‖(2:K)‖))
  have a := congrArg norm (show (2*y+1)^2 = 2^2*(x-r)*(x^2+x*r+r^2-1) by
    linear_combination 4*e+f)
  rw [norm_pow,norm_mul,norm_mul,norm_pow,u,one_mul] at a
  have b : ‖x^2+x*r+r^2-1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    repeat' first
      | apply (norm_add_le_max _ _).trans; apply max_le
      | rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hr
      | rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
      | rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr
      | rw [norm_neg,norm_one]
  have c := (mul_le_of_le_one_right (norm_nonneg (x-r)) b).trans_lt near
  have d := sm (by rw [← a] at c; nlinarith)
  have w : ‖(x-r)*(2*x+r)‖ < 1 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt near
    apply (norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) t).trans hx) hr
  have g : ‖x^2+x*r+r^2-1‖ = 1 := by
    apply le_antisymm b
    rw [show x^2+x*r+r^2-1 = 3*x^2-1-(x-r)*(2*x+r) by ring,dom (w.trans_le d)]
    exact d
  rw [a,g,mul_one]

/-- A local Kummer representative x-r has square norm in the value group,
including at 2 and 37. This does not assert x-r is itself a square. -/
theorem squareNorm (ι : ℚ_[p] →+* K) (iso : ∀ t, ‖ι t‖ = ‖t‖)
    (r : K) (hr : 4*r^3-4*r+1=0) (x y : ℚ_[p]) (e : y^2+y=x^3-x) :
    ∃ z : K, ‖ι x - r‖ = ‖z‖^2 := by
  by_cases hx : 1 < ‖x‖
  · have h : ‖r‖ < ‖ι x‖ := by
      by_contra! h
      rw [iso] at h
      have z := (largeR r hr (hx.trans_le h)).2
      have w := gap hx
      rw [← iso (2*x),map_mul,map_ofNat,norm_mul,iso] at w
      rw [norm_mul] at z
      exact z.not_ge (w.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
    exact ⟨ι (y/x), by rw [dom h,iso,iso]; exact largeX e hx⟩
  have hx' := le_of_not_gt hx
  have hix : ‖ι x‖ ≤ 1 := by rwa [iso]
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
    rw [← iso (2*y+1),← iso (3*x^2-1)] at t
    simp only [map_ofNat,map_add,map_sub,map_one,map_mul,map_pow] at t
    exact t hy
  · refine ⟨1,?_⟩
    rw [norm_one,one_pow]
    refine le_antisymm ?_ (le_of_not_gt hnear)
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hix (by rwa [norm_neg]))


/-- Transport from a local point to a nonzero representative of the same
square class. The output is a unit of the valuation ring times a square. -/
theorem localUnit (ι : ℚ_[p] →+* K) (iso : ∀ t, ‖ι t‖ = ‖t‖)
    (r : K) (hr : 4*r^3-4*r+1=0) (x y : ℚ_[p]) (e : y^2+y=x^3-x)
    (a b : K) (ha : a ≠ 0) (he : a = (ι x - r)*b^2) :
    ∃ u z : K, ‖u‖ = 1 ∧ z ≠ 0 ∧ a = u*z^2 := by
  obtain ⟨w, hw⟩ := squareNorm ι iso r hr x y e
  have t : ‖a‖ = ‖(w*b)^2‖ := by
    rw [he,norm_mul,hw,norm_pow,norm_pow,norm_mul,mul_pow]
  have hn : w*b ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),norm_zero] at t
    exact ha (norm_eq_zero.mp t)
  refine ⟨a/(w*b)^2,w*b,?_,hn,div_mul_cancel₀ _ (pow_ne_zero _ hn) |>.symm⟩
  rw [norm_div,← t,div_self (norm_ne_zero_iff.mpr ha)]

#print axioms squareNorm
#print axioms localUnit
end
end FVLT.Curve37.Local

