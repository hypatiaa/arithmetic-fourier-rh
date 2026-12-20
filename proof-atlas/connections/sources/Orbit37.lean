import Height37
namespace FVLT.Curve37
open WeierstrassCurve FVLT.BSD Filter Topology
theorem fromOrbit :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
    ∀ (v : Fin 12 → ℝ) (tail : ℕ → ℝ) (e M hi lo H : ℝ) (A B : ℕ → ℤ) (a b h : ℕ),
    L 1 = 0 → deriv L 1 = (((∑ i, v i) + e : ℝ) : ℂ) →
    (∀ i, |1000000 * v i - sample i| ≤ 3) →
    (∀ n, |tail n| ≤ (1/4096:ℝ)*(1/2)^n) → HasSum tail e →
    -(6:ℝ)/5 < lo → hi < 9/10 → 0 < M → M ≤ Real.sqrt (hi-lo) →
    heightSize (A 6) (B 6) = size6 →
    (∀ n ≥ 6, IsCoprime (A n) (B n) ∧ 0 < heightSize (A n) (B n) ∧
      ∃ k : ℤ, 0 < k ∧ dbl (A n,B n) = (k*A (n+1),k*B (n+1))) →
    Tendsto (fun n => Real.log (heightSize (A n) (B n)) / 4^n) atTop (𝓝 H) →
    0 < b → 0 < h → ((∑ i, v i) + e)*b = 2*Real.pi/M * H * a →
    (∀ p : ℕ, p.Prime → 0 ≤ discrepancy a b h p) →
    Module.finrank ℤ E.Point = 1 ∧ h = 1 ∧
      lead L = ((2*Real.pi/M * H : ℝ) : ℂ) := by
  obtain ⟨L,hL,ha,cert⟩ := certificate
  refine ⟨L,hL,ha,?_⟩
  intro v tail e M hi lo H A B a b h hz hd boxes bound hs hlow hhi hp hagm seed step lim hb hh rat lower
  apply cert v tail e M hi lo H (fun n => Real.log (heightSize (A n) (B n))) a b h
    hz hd boxes bound hs hlow hhi hp hagm (congrArg Real.log seed) _ lim hb hh rat lower
  intro n hn
  obtain ⟨cop,pos,k,hk,red⟩ := step n hn
  exact reducedStep cop pos hk red

#print axioms fromOrbit
#print axioms height6
#print axioms elliptic
#print axioms origin
#check fromOrbit
end FVLT.Curve37
