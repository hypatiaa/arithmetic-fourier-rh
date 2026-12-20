import Leading
import Arithmetic
noncomputable section
open Filter Topology WeierstrassCurve
namespace FVLT.BSD

/-- Only a neighborhood of one is required for this Taylor calculation. -/
theorem jet (n : ℕ) {f g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1)
    (he : f =ᶠ[𝓝 1] fun z => (z-1)^n * g z) :
    iteratedDeriv n f 1 = (n.factorial : ℂ) * g 1 := by
  induction n generalizing f g with
  | zero => simp [he.eq_of_nhds]
  | succ n ih =>
    let u := fun z => ((n:ℂ)+1)*g z + (z-1)*deriv g z
    have hu : AnalyticAt ℂ u 1 := by
      have hd := hg.deriv
      unfold u
      fun_prop
    have he' : deriv f =ᶠ[𝓝 1] fun z => (z-1)^n * u z := by
      apply he.deriv.trans
      filter_upwards [hg.eventually_analyticAt] with z hz
      have hs : HasDerivAt (fun t : ℂ => t-1) 1 z := (hasDerivAt_id z).sub_const 1
      apply ((hs.fun_pow (n+1)).mul hz.differentiableAt.hasDerivAt).deriv.trans
      dsimp [u]
      push_cast
      ring
    rw [iteratedDeriv_succ',ih hu he',Nat.factorial_succ]
    simp [u]
    ring

/-- WeakBSD specifies a meromorphic function, including freedom to change an isolated
    value. Choose the removable value at one before taking ordinary derivatives. -/
theorem analyticLeading (E : Affine ℚ) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ) ∧
      lead L ≠ 0 ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 /
        ((Module.finrank ℤ E.Point).factorial : ℂ) = lead L := by
  classical
  obtain ⟨f,hf,hr,hn,_⟩ := rankLimit E
  let r := Module.finrank ℤ E.Point
  have hr' : meromorphicOrderAt f 1 = ((r : ℤ) : WithTop ℤ) := by simpa [r] using hr
  obtain ⟨g,hg,hg0,hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf.1 1)).mp hr'
  have hc : lead f = g 1 :=
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg0 hfg
  let F := fun z : ℂ => (z-1)^r * g z
  let L := Function.update f 1 (F 1)
  have he : L =ᶠ[𝓝 1] F := by
    filter_upwards [eventually_nhdsWithin_iff.mp hfg] with z hz
    by_cases hz1 : z = 1
    · simp [L,hz1]
    · have h := hz (by simpa using hz1)
      simpa [L,F,hz1] using h
  have he' : L =ᶠ[𝓝[≠] 1] f := Function.update_eventuallyEq_nhdsNE f 1 1 (F 1)
  have hc' : lead L = lead f := meromorphicTrailingCoeffAt_congr_nhdsNE he'
  have hF : AnalyticAt ℂ F 1 := by unfold F; fun_prop
  refine ⟨L, ⟨fun z => MeromorphicAt.update (hf.1 z) _ _, ?_⟩, hF.congr he.symm,
    (meromorphicOrderAt_congr he').trans hr, hc'.symm ▸ hn, ?_⟩
  · intro z hz
    have h : z ≠ 1 := by intro e; rw [e] at hz; norm_num at hz
    simpa [L,h] using hf.2 z hz
  · rw [jet r hg he, hc', hc]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero r)

/-- Specialize the arithmetic reduction to the coefficient of a genuine continuation.
    No arithmetic invariants or prime comparison theorems are constructed here. -/
theorem conditionalFormula (E : Affine ℚ) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ) ∧
      ∀ (Ω R : ℂ) (t T a b h : ℕ), t ≠ 0 → a ≠ 0 → b ≠ 0 → h ≠ 0 →
      lead L * (t:ℂ)^2 * b = Ω * R * T * a →
      discrepancy a b h 2 = 0 →
      (∀ p : ℕ, p.Prime → p ≠ 2 → ∃ y : ℤ, discrepancy a b h p + y = 0 ∧
        ((0 ≤ discrepancy a b h p ∧ 0 ≤ y) ∨ y = 0)) →
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 /
        ((Module.finrank ℤ E.Point).factorial : ℂ) = Ω * R * h * T / (t:ℂ)^2 := by
  obtain ⟨L,hl,ha,hr,_,hj⟩ := analyticLeading E
  refine ⟨L,hl,ha,hr,?_⟩
  intro Ω R t T a b h ht h1 h2 hh hq hv hp
  exact hj.trans (leadingFromComparisons _ Ω R t T a b h ht h1 h2 hh hq hv hp)

#print axioms jet
#print axioms analyticLeading
#print axioms conditionalFormula
end FVLT.BSD
