import Reduction37
import OAI.NumberTheory.BSD.RADCOM
namespace FVLT.Curve37
open WeierstrassCurve FVLT.BSD

theorem rankPositive : 0 < Module.finrank ℤ E.Point := by
  obtain ⟨hex, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance
  obtain ⟨L,hL,_⟩ := hex
  obtain ⟨a,_,hr⟩ := hrank L hL
  change Module.rank ℤ E.Point = (a : Cardinal) at hr
  rw [Module.finrank_eq_of_rank_eq hr]
  have hi : LinearIndependent ℤ (fun _ : Unit => P) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv i
    have hz : v i • P = 0 := by simpa [Subsingleton.elim i ()] using hv
    let z := v i
    change z = 0
    by_contra hn
    have k := integralQuadratic P z
    change z • P = 0 at hz
    rw [hz,Hzero] at k
    have hp : 0 < H P := by linarith [HP.1]
    exact (show 0 < (z:ℝ)^2 * H P by positivity).ne k
  have t := hi.cardinal_le_rank
  rw [hr] at t
  norm_num at t
  exact t

theorem atCenter {L : ℂ → ℂ} (ha : AnalyticAt ℂ L 1)
    (hr : meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)) :
    L 1 = 0 := by
  by_contra hn
  have hz := meromorphicOrderAt_mul_of_ne_zero (f := (1 : ℂ → ℂ)) ha hn
  rw [mul_one,hr] at hz
  norm_num at hz
  exact rankPositive.ne hz.symm

theorem central : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
    AnalyticAt ℂ L 1 ∧ L 1 = 0 := by
  obtain ⟨L,hL,ha,hr,_⟩ := analyticLeading E
  exact ⟨L,hL,ha,atCenter ha hr⟩

#print axioms rankPositive
#print axioms central
end FVLT.Curve37
