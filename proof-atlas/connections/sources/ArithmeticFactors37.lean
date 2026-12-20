import Neron37
namespace FVLT.Curve37
open FVLT.BSD
noncomputable section

def torsionOrder := Nat.card (AddCommGroup.torsion E.Point)
theorem torsionOne : torsionOrder = 1 := by
  have sub : Subsingleton (AddCommGroup.torsion E.Point) := by
    have e (z : AddCommGroup.torsion E.Point) : z.val = 0 := by
      have t : IsOfFinAddOrder z.val := z.property
      obtain ⟨n,p,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t
      exact torsionFree z.val n p.ne' h
    exact ⟨fun x y => Subtype.ext ((e x).trans (e y).symm)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨sub,inferInstance⟩

theorem uniqueGeneratorCoordinate (Q : E.Point) : ∃! n : ℤ, n • P = Q := by
  obtain ⟨n,h⟩ := generator Q
  refine ⟨n,h,?_⟩
  intro m hm
  have a : (m-n) • P = 0 := by rw [sub_zsmul,hm,h,add_neg_cancel]
  have b := integralQuadratic P (m-n)
  rw [a,Hzero] at b
  by_contra ne
  have hn : m-n ≠ 0 := sub_ne_zero.mpr ne
  have p : 0 < H P := by linarith [HP.1]
  exact (show 0 < ((↑(m-n:ℤ):ℝ)^2)*H P by positivity).ne b

def pairing (Q R : E.Point) := (H (Q+R) - H Q - H R)/2
def regulator := Matrix.det (Matrix.of (fun _ _ : Fin 1 => pairing P P))
theorem regulatorEq : regulator = H P := by
  have t := quadratic P 2
  rw [two_smul] at t
  norm_num at t
  rw [regulator,Matrix.det_fin_one]
  change pairing P P = _
  unfold pairing
  linarith

def T := ∏ᶠ q : Nat.Primes, tamagawa q
def normalized (L : ℂ → ℂ) :=
  (lead L).re * (torsionOrder:ℝ)^2 / (neronPeriod * regulator * T)

theorem normalize {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L) :
    normalized L = D37 / (omega37 * H P) := by
  simp [normalized, (leading37 hc hd).1,fullPeriod,regulatorEq,T,productOne,torsionOne]

theorem normalizedInterval {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L) :
    0 < normalized L ∧ normalized L < 2 := by
  rw [normalize hc hd]; exact quotient

/-- Given a positive candidate h, the remaining arithmetic comparison
    says that the normalized quotient is an integral multiple of h. -/
theorem finishIfMultiple {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L)
    (h : ℕ) (hh : 0 < h) (hdiv : ∃ k : ℕ, normalized L = (↑(h*k : ℕ):ℝ)) :
    h = 1 ∧ lead L = ((neronPeriod * regulator * h * T / (torsionOrder:ℝ)^2 : ℝ):ℂ) := by
  obtain ⟨k,hk⟩ := hdiv
  have e := normalizedInterval hc hd
  rw [hk] at e
  have hk' : 0 < h*k := by exact_mod_cast e.1
  have h2 : h*k < 2 := by exact_mod_cast e.2
  have one : h*k = 1 := by omega
  have h1 : h = 1 := by
    have dv : h ∣ 1 := ⟨k,one.symm⟩
    have := Nat.le_of_dvd (by decide : 0 < 1) dv
    omega
  rw [normalize hc hd,one,Nat.cast_one] at hk
  have p : 0 < omega37 * H P := mul_pos (by linarith [periodBound]) (by linarith [HP.1])
  have r := (div_eq_one_iff_eq p.ne').mp hk
  exact ⟨h1,by simp [(leading37 hc hd).1,h1,r,fullPeriod,regulatorEq,T,productOne,torsionOne]⟩

#print axioms torsionOne
#print axioms regulatorEq
#print axioms normalizedInterval
#print axioms finishIfMultiple
#check finishIfMultiple
end
end FVLT.Curve37
