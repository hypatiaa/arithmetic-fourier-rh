import Moments37
import Split37
namespace FVLT.Curve37
open Real MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem momentDerivative (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (h : Matches P.f) (w : ℂ)
    (inv : ∀ x > 0, P.f x⁻¹ = w*(x:ℂ)^2 * P.f x)
    (hz : mellin P.f 1 = 0) :
    w = -1 ∧ deriv (mellin P.f) 1 = (↑(D37/c37) : ℂ) := by
  have h0 := (hP.hasMellin 1).1
  obtain ⟨h1,hder⟩ := mellin_hasDerivAt_of_isBigO_rpow (s:=1) (a:=2) (b:=0)
    P.hf_int (hP.hf_top _) (by norm_num) (hP.hf_zero _) (by norm_num)
  simp only [MellinConvergent,sub_self,Complex.cpow_zero,one_smul] at h0 h1
  obtain ⟨b,d⟩ := moments h
  simp only [mellin,sub_self,Complex.cpow_zero,one_smul] at hz
  rw [foldAtOne P.f w h0 inv,b] at hz
  have n : ((mass37/c37 : ℝ):ℂ) ≠ 0 := by exact_mod_cast (div_pos massPositive.2 cp).ne'
  have e := (mul_eq_zero.mp hz).resolve_right n
  have hw : w = -1 := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
  refine ⟨hw,?_⟩
  rw [hder.deriv]
  simp only [mellin,sub_self,Complex.cpow_zero,one_smul]
  rw [foldLog _ w h1 inv,d,hw]
  push_cast
  ring

theorem unscale {L J K : ℂ → ℂ}
    (hl : AnalyticAt ℂ L 1) (z : L 1 = 0)
    (hk : DifferentiableAt ℂ K 1) (val : K 1 = (c37:ℂ)⁻¹)
    (near : J =ᶠ[𝓝 1] K*L)
    (hd : deriv J 1 = (↑(D37/c37) : ℂ)) :
    deriv L 1 = (D37:ℂ) := by
  rw [near.deriv_eq,deriv_mul hk hl.differentiableAt,z,val,mul_zero,zero_add] at hd
  push_cast at hd
  have n : (c37:ℂ) ≠ 0 := by exact_mod_cast cp.ne'
  apply mul_left_cancel₀ (inv_ne_zero n)
  rw [hd,div_eq_mul_inv,mul_comm]

#print axioms momentDerivative
#print axioms unscale
end
end FVLT.Curve37
