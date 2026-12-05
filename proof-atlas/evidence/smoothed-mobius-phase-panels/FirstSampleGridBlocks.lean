import FirstSampleGridFormula

/-! Paired real and imaginary enclosure builder for signed quadrature nodes. -/

open Lean Elab Term Meta BSN Enclosure

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstSample.Grid

open Complex FirstSampleContour

theorem cosh_at_half (x : ℝ) :
    Real.cosh x = (Real.exp x + Real.exp (-x)) * sfrac false 1 2 := by
  rw [Real.cosh_eq, sfrac_false_div]
  ring

theorem sinh_at_half (x : ℝ) :
    Real.sinh x = (Real.exp x - Real.exp (-x)) * sfrac false 1 2 := by
  rw [Real.sinh_eq, sfrac_false_div]
  ring

def gridRange (σ : ℝ) (a b : ℕ) : ℂ := ∑ i ∈ Finset.Ico a b, gridRow σ i

theorem gridRange_re (σ : ℝ) (a b : ℕ) :
    (gridRange σ a b).re = ∑ i ∈ Finset.Ico a b, (gridRow σ i).re :=
  map_sum Complex.reCLM (gridRow σ) (Finset.Ico a b)

theorem gridRange_im (σ : ℝ) (a b : ℕ) :
    (gridRange σ a b).im = ∑ i ∈ Finset.Ico a b, (gridRow σ i).im :=
  map_sum Complex.imCLM (gridRow σ) (Finset.Ico a b)

private meta def mkGridRowNear (σ : RNear) (π : RNear) (i : ℕ) : MetaM CNear := do
  if i ≥ 1537 then throwError "Grid row {i} is out of range"
  let n := decide (i < 768)
  let j := if n then 768 - i else i - 768
  let p := if n then 88449088 - j else 88449088 + j
  let d := 10^27
  let high := 10^40
  let wProof := mkAppN (mkConst ``Enclosure.Real.IsNear.const)
    #[toExpr n, natLitShared j, natLitShared 128]
  let w : RNear := { proof := wProof, x := mkSfracR n j 128, neg := n, cn := j, cd := 128, rn := 0, rd := 1 }
  let u ← mkConstNear p 128
  let half ← mkConstNear 1 2
  let hlog ← mkLogNearOf (p^2 + j^2) 16384 high high
  let l ← mulNear half hlog
  let arg ← mkArctanNearGen j p high
  let arg ← if n then negNear arg else pure arg
  let t ← mkConstNear 12000701331193 4
  let angle ← mulNear π w
  let ep ← mkGridExpImageNear angle d
  let em ← mkGridExpImageNear (← negNear angle) d
  let hp ← mulNear (← addNear ep em) half
  let hm ← mulNear (← subNear ep em) half
  let coshCert ← ofEqNear (mkRealFn ``Real.cosh angle.x)
    (mkApp (mkConst ``cosh_at_half) angle.x) hp
  let sinhCert ← ofEqNear (mkRealFn ``Real.sinh angle.x)
    (mkApp (mkConst ``sinh_at_half) angle.x) hm
  let two ← mkConstNear 2 1
  let dr ← mulNear two (← mulNear (← mkSinImageNear angle d) sinhCert)
  let di ← mulNear two (← mulNear (← mkCosImageNear angle d) coshCert)
  let er ← subNear (← subNear (← mulNear t arg) (← mulNear σ l))
    (← mulNear (← mulNear two π) (← mulNear u w))
  let ei ← addNear (← subNear (← negNear (← mulNear t l)) (← mulNear σ arg))
    (← mulNear π (← subNear (← mulNear u u) (← mulNear w w)))
  let e ← mkGridExpImageNear er d
  let re ← mulNear e (← mkCosImageNear ei d)
  let im ← mulNear e (← mkSinImageNear ei d)
  let inv ← mkInvImageNear (← addNear (← mulNear dr dr) (← mulNear di di)) d
  let nr := re
  let ni := im
  let re ← recentreToBits 112 (← mulNear (← addNear (← mulNear nr dr) (← mulNear ni di)) inv)
  let im ← recentreToBits 112 (← mulNear (← subNear (← mulNear ni dr) (← mulNear nr di)) inv)
  let row := mkApp2 (mkConst ``gridRow) σ.x (natLitShared i)
  let args := #[σ.x, toExpr n, natLitShared j]
  let re ← ofEqNear (mkApp (mkConst ``Complex.re) row) (mkAppN (mkConst ``gridEval_re) args) re
  let im ← ofEqNear (mkApp (mkConst ``Complex.im) row) (mkAppN (mkConst ``gridEval_im) args) im
  return { re, im }

private meta def mkGridBlockNear (reflected : Bool) (a b : ℕ) : MetaM Expr := do
  let σ ← mkRatConstNear (if reflected then -(11/50 : ℚ) else 61/50)
  let π ← mkPiNear (10^40)
  let cache ← IO.mkRef ({} : Std.HashMap ℕ CNear)
  let term (i : ℕ) := do
    if let some r := (← cache.get)[i]? then return r
    let r ← mkGridRowNear σ π i
    cache.modify (·.insert i r)
    return r
  let part (name : Name) := withLocalDeclD `i (mkConst ``Nat) fun i =>
    mkLambdaFVars #[i] (mkApp (mkConst name) (mkApp2 (mkConst ``gridRow) σ.x i))
  let re ← mkFinsetIcoSumNear (fun i => return (← term i).re) (← part ``Complex.re) a b
  let im ← mkFinsetIcoSumNear (fun i => return (← term i).im) (← part ``Complex.im) a b
  let args := #[σ.x, natLitShared a, natLitShared b]
  let z := mkAppN (mkConst ``gridRange) args
  let re ← ofEqNear (mkApp (mkConst ``Complex.re) z) (mkAppN (mkConst ``gridRange_re) args) re
  let im ← ofEqNear (mkApp (mkConst ``Complex.im) z) (mkAppN (mkConst ``gridRange_im) args) im
  return mkAppN (mkConst ``Enclosure.Complex.IsNear.of_parts)
    #[z, toExpr re.neg, natLitShared re.cn, natLitShared re.cd, natLitShared re.rn, natLitShared re.rd,
      toExpr im.neg, natLitShared im.cn, natLitShared im.cd, natLitShared im.rn, natLitShared im.rd,
      re.proof, im.proof]

/-- Proof-producing rectangle for an actual direct (0) or reflected (1) grid block. -/
elab "firstGridBlockNear% " which:num lo:num hi:num : term =>
  mkGridBlockNear (which.getNat != 0) lo.getNat hi.getNat

end FVLT.PhaseAwarePanels.FirstSample.Grid
