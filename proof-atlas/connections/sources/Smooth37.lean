import VerifiedMellin37
namespace FVLT.Curve37
open WeierstrassCurve
noncomputable section
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem noLift (x y : ℤ_[37]) (h : y^2+y=x^3-x)
    (hx : PadicInt.toZMod x = 5) (hy : PadicInt.toZMod y = 18) : False := by
  have dvd (t : ℤ_[37]) (e : PadicInt.toZMod t = 0) : (37:ℤ_[37]) ∣ t := by
    have a := congrArg ZMod.val e
    simpa using (PadicInt.zmodRepr_eq_zero_iff_dvd (x:=t)).mp (by simpa using a)
  obtain ⟨u,hu⟩ := dvd (x-5) (by simp [hx,map_ofNat])
  obtain ⟨v,hv⟩ := dvd (y-18) (by simp [hy,map_ofNat])
  rw [sub_eq_iff_eq_add.mp hu,sub_eq_iff_eq_add.mp hv] at h
  have t : (37:ℤ_[37]) * (6+37*(v^2+v-2*u-15*u^2-37*u^3)) = 37*0 := by
    linear_combination h
  have he := mul_left_cancel₀ (by norm_num : (37:ℤ_[37]) ≠ 0) t
  have r := congrArg (PadicInt.toZMod (p:=37)) he
  have e : (37:ZMod 37) = 0 := by decide
  have z : (6:ZMod 37) = 0 := by simpa [e,map_ofNat] using r
  exact (by decide : (6:ZMod 37) ≠ 0) z

theorem smooth37 (x y : ℤ_[37]) (h : y^2+y=x^3-x) :
    (curve (ZMod 37)).toAffine.Nonsingular (PadicInt.toZMod x) (PadicInt.toZMod y) := by
  have he := congrArg (PadicInt.toZMod (p:=37)) h
  simp only [map_add,map_sub,map_pow] at he
  rw [Affine.nonsingular_iff,Affine.equation_iff]
  constructor
  · simpa [curve,sub_eq_add_neg] using he
  · simp [curve]
    by_contra! hbad
    have hy : PadicInt.toZMod y = 18 := by
      have t : ∀ b : ZMod 37, b = -b-1 → b=18 := by decide +kernel
      exact t _ hbad.2
    rw [hy] at he
    have t : ∀ a : ZMod 37, 0 = 3*a^2 + -1 → 18^2+18 = a^3-a → a=5 := by decide +kernel
    exact noLift x y h (t _ (by simpa [sub_eq_add_neg] using hbad.1) he) hy

theorem smooth (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) (h : y^2+y=x^3-x) :
    (curve (ZMod p)).toAffine.Nonsingular (PadicInt.toZMod x) (PadicInt.toZMod y) := by
  by_cases e : p=37
  · subst p; exact smooth37 x y h
  have hd : (curve (ZMod p)).Δ ≠ 0 := by
    rw [discr,← Nat.cast_ofNat (R:=ZMod p) (n:=37),Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => e ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 37)).mp d)
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
  rw [Affine.equation_iff]
  simpa [curve,sub_eq_add_neg] using congrArg (PadicInt.toZMod (p:=p)) h

#print axioms smooth
end
end FVLT.Curve37
