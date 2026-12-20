import Index37
namespace FVLT.Curve37
open WeierstrassCurve
noncomputable section
set_option maxHeartbeats 1400000
variable {p : ℕ} [Fact p.Prime]

theorem largeY (x y : ℚ_[p]) (e : y^2+y=x^3-x)
    (h : ¬ (‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1)) : 1 < ‖y‖ ∧ ‖x‖ < ‖y‖ := by
  have t : 1 < ‖x‖ → ‖x‖ < ‖y‖ := by
    intro hx
    by_contra! hy
    have k : ‖x‖^3 ≤ ‖x‖^2 := by
      rw [← norm_pow,show x^3=y^2+y+x by linear_combination -e]
      apply (Padic.nonarchimedean _ _).trans
      apply max_le
      · apply (Padic.nonarchimedean _ _).trans
        rw [norm_pow]
        exact max_le (by gcongr) (by nlinarith)
      · nlinarith
    nlinarith [mul_pos (sub_pos.mpr hx) (sq_pos_of_pos (lt_trans zero_lt_one hx))]
  by_cases hx : 1 < ‖x‖
  · exact ⟨hx.trans (t hx),t hx⟩
  have u : 1 < ‖y‖ := lt_of_not_ge (fun w => h ⟨le_of_not_gt hx,w⟩)
  exact ⟨u,lt_of_le_of_lt (le_of_not_gt hx) u⟩

theorem padicSmall (a : ℤ_[p]) (h : ‖(a:ℚ_[p])‖ < 1) :
    PadicInt.toZMod a = 0 := by
  apply ZMod.val_injective p
  rw [PadicInt.val_toZMod_eq_zmodRepr,ZMod.val_zero]
  exact PadicInt.zmodRepr_eq_zero_iff_dvd.mpr ((PadicInt.norm_lt_one_iff_dvd a).mp h)

/-- An integral projective representative with a unit coordinate and
    nonsingular reduction, including the nonintegral affine chart. -/
theorem projectiveLift (x y : ℚ_[p]) (e : y^2+y=x^3-x) :
    ∃ a b c : ℤ_[p], c ≠ 0 ∧ (b=1 ∨ c=1) ∧
      (a:ℚ_[p]) = x*c ∧ (b:ℚ_[p]) = y*c ∧
      (curve (ZMod p)).toProjective.Nonsingular
        ![PadicInt.toZMod a, PadicInt.toZMod b, PadicInt.toZMod c] := by
  by_cases h : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1
  · let a : ℤ_[p] := ⟨x,h.1⟩
    let b : ℤ_[p] := ⟨y,h.2⟩
    refine ⟨a,b,1,one_ne_zero,.inr rfl,by simp [a],by simp [b],?_⟩
    rw [map_one,Projective.nonsingular_some]
    apply smooth
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_add,map_pow,map_sub,map_pow]
    exact e
  obtain ⟨hy,hx⟩ := largeY x y e h
  have hp := lt_trans zero_lt_one hy
  have hn := norm_pos_iff.mp hp
  have ha : ‖x/y‖ < 1 := by rw [norm_div,div_lt_one hp]; exact hx
  have hc : ‖y⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hy
  let a : ℤ_[p] := ⟨x/y,ha.le⟩
  let c : ℤ_[p] := ⟨y⁻¹,hc.le⟩
  refine ⟨a,1,c,?_,.inl rfl,?_,?_,?_⟩
  · exact fun h0 => (inv_ne_zero hn) ((PadicInt.coe_eq_zero (x:=c)).mpr h0)
  · exact div_eq_mul_inv x y
  · simpa [c] using (mul_inv_cancel₀ hn).symm
  · rw [padicSmall a ha,padicSmall c hc,map_one]
    exact Projective.nonsingular_zero

#print axioms projectiveLift
end
end FVLT.Curve37
