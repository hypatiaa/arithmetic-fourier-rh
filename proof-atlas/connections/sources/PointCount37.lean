import Fibres37
import Model37
namespace FVLT.Curve37
open WeierstrassCurve
open OAI.NumberTheory.Transcendence.Modularity
noncomputable section
set_option maxHeartbeats 1500000
variable {p : ℕ} [Fact p.Prime]

theorem countsOver (hd : (curve (ZMod p)).Δ ≠ 0) :
    Nat.card (curve (ZMod p)).toAffine.Point =
      (∑ i ∈ Finset.range p, Nat.card (fibre (i:ZMod p)))+1 := by
  classical
  let W := (curve (ZMod p)).toAffine
  have h (x y : ZMod p) : W.Nonsingular x y ↔ y^2+y=x^3-x := by
    rw [← W.equation_iff_nonsingular_of_Δ_ne_zero hd, Affine.equation_iff]
    simp [W,curve,sub_eq_add_neg]
  let e : W.Point ≃ Option (Σ x : ZMod p, fibre x) := {
    toFun
      | .zero => none
      | .some x y hy => some ⟨x,y,(h x y).mp hy⟩
    invFun
      | none => .zero
      | some ⟨x,y,hy⟩ => .some x y ((h x y).mpr hy)
    left_inv := by intro z; cases z <;> rfl
    right_inv := by rintro (_|⟨x,y,hy⟩) <;> rfl }
  let ft : ∀ x : ZMod p, Fintype (fibre x) := fun _ => by unfold fibre; infer_instance
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_sigma]
  congr 1
  let j : Fin p ≃ ZMod p := {
    toFun i := (i.val : ZMod p)
    invFun x := ⟨x.val,x.val_lt⟩
    left_inv i := by ext; simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
    right_inv x := ZMod.natCast_zmod_val x }
  rw [← j.sum_comp (fun x => Nat.card (fibre x)),← Fin.sum_univ_eq_sum_range]
  rfl

theorem goodTrace (hd : (curve (ZMod p)).Δ ≠ 0) (hb : p ≠ 37) :
    EC.redPair (curve (ZMod p)) = (trace p, (p:ℤ)) := by
  rw [EC.redPair,ite_eq_left hd,Nat.card_zmod,countsOver hd]
  congr 1
  by_cases hp : p = 2
  · subst p
    have u (x : ZMod 2) : Nat.card (fibre x) = 2 := by
      unfold fibre
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      have ht : ∀ y : ZMod 2, y^2 + y = 0 := by decide +revert +kernel
      have hx : ∀ z : ZMod 2, z^3 - z = 0 := by decide +revert +kernel
      rw [Finset.filter_true_of_mem (fun y _ => (ht y).trans (hx x).symm),Finset.card_univ,ZMod.card]
    norm_num [Finset.sum_range_succ,u,trace]
  · rw [trace,ite_eq_right hp,ite_eq_right hb]
    push_cast
    rw [Finset.sum_congr (s₁:=Finset.range p) rfl
      (fun i hi => fibreCount i (Finset.mem_range.mp hi) hp),Finset.sum_add_distrib]
    simp

theorem localLaw : LocalLaw := by
  intro q
  rw [toFinite]
  obtain ⟨p,pp⟩ := q
  have : Fact (Nat.Prime p) := ⟨pp⟩
  change EC.redPair (curve (ZMod p)) = (trace p,if p = 37 then 0 else (p:ℤ))
  by_cases h : p=37
  · subst p
    simpa [trace] using bad37
  · have hd : (curve (ZMod p)).Δ ≠ 0 := by
      rw [discr,← Nat.cast_ofNat (R:=ZMod p) (n:=37),Ne,ZMod.natCast_eq_zero_iff]
      exact fun e => h ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 37)).mp e)
    rw [ite_eq_right h]
    exact goodTrace hd h

#print axioms countsOver
#print axioms localLaw
end
end FVLT.Curve37
