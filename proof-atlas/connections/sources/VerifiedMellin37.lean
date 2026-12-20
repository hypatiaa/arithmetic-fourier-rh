import PointCount37
namespace FVLT.Curve37
open WeierstrassCurve FVLT.BSD Filter Topology
open OAI.NumberTheory
set_option maxHeartbeats 2400000

theorem allCoefficients (n : ℕ) : E.LFunction n = coeff n := by
  obtain ⟨A,_,hp⟩ := RankCircuits.LT.modularity E inferInstance
  obtain ⟨he,hc⟩ := recover A hp
  exact (hc n).trans (coeffMatch (matchData A localLaw he) n)

theorem mellin37 :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ Differentiable ℂ L ∧
      L 1 = 0 ∧ deriv L 1 = (D37:ℂ) ∧ Module.finrank ℤ E.Point = 1 ∧
      (∀ Q : E.Point, ∃ n : ℤ, n • P = Q) :=
  identification_of_local localLaw

theorem rankOne : Module.finrank ℤ E.Point = 1 := by
  obtain ⟨_,_,_,_,_,r,_⟩ := mellin37
  exact r

theorem generator (Q : E.Point) : ∃ n : ℤ, n • P = Q := generates rankOne Q

theorem valueAndDerivative {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L) :
    L 1 = 0 ∧ deriv L 1 = (D37:ℂ) := by
  obtain ⟨F,hF,hD,hz,hj,_⟩ := mellin37
  have he : L =ᶠ[𝓝 (2:ℂ)] F := by
    filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
      (show (3:ℝ)/2 < (2:ℂ).re by norm_num)] with s hs
    exact (hc.2 s hs).trans (hF.2 s hs).symm
  have e : L = F := by
    have h1 : AnalyticOnNhd ℂ L Set.univ := fun z _ => hd.analyticAt z
    have h2 : AnalyticOnNhd ℂ F Set.univ := fun z _ => hD.analyticAt z
    exact funext fun z => h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ
      (Set.mem_univ (2:ℂ)) he (Set.mem_univ z)
  rw [e]
  exact ⟨hz,hj⟩

theorem leading37 {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L) :
    lead L = (D37:ℂ) ∧ 1/5 < (lead L).re ∧ (lead L).re < 2/5 := by
  obtain ⟨z,d⟩ := valueAndDerivative hc hd
  have hz := (hd.analyticAt 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero z
    (by rw [d]; exact_mod_cast (show 0 < D37 by linarith [interval37.2.1]).ne')
  have ho : meromorphicOrderAt L 1 = 1 := by rw [(hd.analyticAt 1).meromorphicOrderAt_eq,hz]; rfl
  have lt : lead L = deriv L 1 := by
    have h := (hd.analyticAt 1).meromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt
    rw [ho] at h
    have y := hasDerivAt_iff_tendsto_slope.mp (hd 1).hasDerivAt
    apply tendsto_nhds_unique (show Tendsto (slope L 1) (𝓝[≠] 1) (𝓝 (lead L)) from ?_) y
    unfold lead
    convert h using 1
    ext s
    simp [slope_def_field,z,sub_eq_add_neg,div_eq_mul_inv,smul_eq_mul,mul_comm]
  rw [lt,d]
  simpa using interval37.2

theorem remainingArithmetic {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L)
    {a b h : ℕ} (hb : 0 < b) (hh : 0 < h)
    (rat : (lead L).re * b = omega37 * H P * a)
    (bound : ∀ p : ℕ, p.Prime → 0 ≤ discrepancy a b h p) :
    h = 1 ∧ lead L = ((omega37 * H P : ℝ):ℂ) := by
  rw [(leading37 hc hd).1,Complex.ofReal_re] at rat
  obtain ⟨h1,h2⟩ := arithmetic hb hh rat bound
  exact ⟨h1,(leading37 hc hd).1.trans (congrArg Complex.ofReal h2)⟩

#print axioms remainingArithmetic
#print axioms allCoefficients
#print axioms mellin37
#print axioms rankOne
#print axioms generator
#print axioms valueAndDerivative
#print axioms leading37
end FVLT.Curve37
