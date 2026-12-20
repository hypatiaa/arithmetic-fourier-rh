import Cusp37
namespace FVLT.Curve37
open OAI.NumberTheory OAI.NumberTheory.RankCircuits.XL.Classic
open Cadence CongruenceSubgroup UpperHalfPlane WeierstrassCurve FVLT.BSD
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
set_option maxHeartbeats 2400000

theorem identification_of_local (law : LocalLaw) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ Differentiable ℂ L ∧
      L 1 = 0 ∧ deriv L 1 = (D37:ℂ) ∧ Module.finrank ℤ E.Point = 1 ∧
      (∀ Q : E.Point, ∃ n : ℤ, n • P = Q) := by
  obtain ⟨A,⟨N,hn⟩,hp⟩ := RankCircuits.LT.modularity E inferInstance
  obtain ⟨hp',hc⟩ := recover A hp
  have h := matchData A law hp'
  have hN := level h hn
  subst N
  obtain ⟨f,hs,he⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨w,hw,hw'⟩ : ∃ w : ℂ, w ≠ 0 ∧ fricke 37 f = -w • (f : ℍ → ℂ) := by
    rcases he with he|he
    · exact ⟨-1,by norm_num,by simpa using he⟩
    · exact ⟨1,one_ne_zero,by simpa using he⟩
  have diff := plain_diff (fe hw hw').1
  have isL : EllipticRank.IsLFunction E (plain f) := by
    refine ⟨diff,?_⟩
    intro s hσ
    rw [plain_eq hs hσ]
    unfold EllipticRank.localFactor
    simp_rw [hp]
    exact A.euler hσ
  have cont : HasseWeil.HasMeromorphicContinuation E (plain f) := by
    refine ⟨fun z => (diff.analyticAt z).meromorphicAt,?_⟩
    intro s hσ
    rw [plain_eq hs hσ]
    change LSeries A.tune s = LSeries (fun n => (E.LFunction n : ℂ)) s
    simp_rw [hc]
    rfl
  obtain ⟨m,heq,hm⟩ := (OAI.NumberTheory.BSD.RADCOM.main E inferInstance).2 _ isL
  change Module.rank ℤ E.Point = (m : Cardinal) at hm
  have ha := diff.analyticAt 1
  have hr : meromorphicOrderAt (plain f) 1 = (Module.finrank ℤ E.Point : WithTop ℤ) := by
    rw [ha.meromorphicOrderAt_eq,heq,ENat.map_natCast,Module.finrank_eq_of_rank_eq hm]
    rfl
  have hz := atCenter ha hr
  have d := (plainDerivative h f hs w hw hw' hz).2
  have rank := simpleZero ha hr hz (by rw [d]; exact_mod_cast (show 0 < D37 by linarith [interval37.2.1]).ne')
  exact ⟨plain f,cont,diff,hz,d,rank,generates rank⟩

#print axioms identification_of_local
end FVLT.Curve37
