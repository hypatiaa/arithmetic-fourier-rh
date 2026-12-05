module

public import FirstSampleShortSumBatch
public meta import FirstSampleShortSumBatch

/-! The literal rational checks for the final paired short-sum disk certificate. -/

@[expose] public section

open Lean Elab Term Meta BSN Enclosure
open scoped BigOperators

namespace FVLT.PhaseAwarePanels.FirstSampleShortSum

theorem disks_of_literal_components
    (h0 : |(∑ n ∈ Finset.Ico 1 691009, component false false n) - 5875442868327698 / 10000000000000000| ≤ 1 / 20000000000000)
    (h1 : |(∑ n ∈ Finset.Ico 1 691009, component false true n) - 983657933600666 / 10000000000000000| ≤ 1 / 20000000000000)
    (h2 : |(∑ n ∈ Finset.Ico 1 691009, component true false n) - 69114771857970743943 / 10000000000000000| ≤ 1 / 20000000000000)
    (h3 : |(∑ n ∈ Finset.Ico 1 691009, component true true n) - 5695581463677182702 / 10000000000000000| ≤ 1 / 20000000000000) :
    directDisk ∧ reflectedDisk := by
  have hden : (10 : ℝ) ^ (16 : ℕ) = 10000000000000000 := by norm_num
  apply disks_of_components
  · simpa only [hden] using h0
  · simpa only [hden] using h1
  · simpa only [hden] using h2
  · simpa only [hden] using h3

private meta def verifyShortSumComponent (proof q eps : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType proof)
  let_expr Enclosure.Real.IsNear x neg cn cd rn rd := ty
    | throwError "expected a short-sum component enclosure, got {ty}"
  let neg ← whnf neg
  mkVerifyLe `certifiedPairedShortSumDisks x q eps proof (neg.isConstOf ``Bool.true)
    (← BSN.evalNat cn) (← BSN.evalNat cd) (← BSN.evalNat rn) (← BSN.evalNat rd)

/-- Compare the four full-sum intervals with their fixed rational centers. -/
elab "certifiedPairedShortSumDisks% " rectangle:ident : term => do
  let rect ← elabTerm rectangle none
  let tail ← mkAppM ``And.right #[rect]
  let refl ← mkAppM ``And.right #[tail]
  let dr ← mkAppM ``And.left #[rect]
  let di ← mkAppM ``And.left #[tail]
  let rr ← mkAppM ``And.left #[refl]
  let ri ← mkAppM ``And.right #[refl]
  let qdr ← elabTerm (← `((5875442868327698 / 10000000000000000 : ℝ))) none
  let qdi ← elabTerm (← `((983657933600666 / 10000000000000000 : ℝ))) none
  let qrr ← elabTerm (← `((69114771857970743943 / 10000000000000000 : ℝ))) none
  let qri ← elabTerm (← `((5695581463677182702 / 10000000000000000 : ℝ))) none
  let eps ← elabTerm (← `((1 / 20000000000000 : ℝ))) none
  return mkAppN (mkConst ``disks_of_literal_components)
    #[← verifyShortSumComponent dr qdr eps, ← verifyShortSumComponent di qdi eps,
      ← verifyShortSumComponent rr qrr eps, ← verifyShortSumComponent ri qri eps]

end FVLT.PhaseAwarePanels.FirstSampleShortSum
