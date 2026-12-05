import Enclosure.BinarySplit.Tactic.Enclosures

/-! Exponential enclosures for arguments already enclosed by the binary-split library. -/

open Lean Meta BSN Enclosure

namespace FVLT.PhaseAwarePanels.FirstSample

theorem exp_near_signed_pos (u v : ℕ) :
    Real.exp (sfrac false u v) = Real.exp ((u : ℝ) / v) := by simp [sfrac]

theorem exp_near_signed_neg (u v : ℕ) :
    Real.exp (sfrac true u v) = Real.exp (-(u : ℝ) / v) := by simp [sfrac, neg_div]

theorem exp_near_image {x : ℝ} {neg : Bool} {cn cd rn rd an ad er ed : ℕ}
    (hx : Real.IsNear x neg cn cd rn rd)
    (hc : Real.IsNear (Real.exp (sfrac neg cn cd)) false an ad er ed)
    (hrd : Nat.ble 1 rd) (had : Nat.ble 1 ad) (hed : Nat.ble 1 ed)
    (hr : Nat.ble rn rd) :
    Real.IsNear (Real.exp x) false an ad
      (((2 * (an * ed + er * ad)) * rn) + er * ad * rd) (ad * ed * rd) := by
  have hrdR : 0 < (rd : ℝ) := pos_real_of_ble hrd
  have hadR : 0 < (ad : ℝ) := pos_real_of_ble had
  have hedR : 0 < (ed : ℝ) := pos_real_of_ble hed
  have hρ : (rn : ℝ) / rd ≤ 1 := by
    rw [div_le_one hrdR]
    exact_mod_cast Nat.le_of_ble_eq_true hr
  let c := sfrac neg cn cd
  have hdist : |x - c| ≤ (rn : ℝ) / rd := hx
  have hce : Real.exp c ≤ (an : ℝ) / ad + (er : ℝ) / ed := by
    simpa [c, sfrac_false_div] using hc.upper
  have hmove : |Real.exp x - Real.exp c| ≤
      2 * ((an : ℝ) / ad + (er : ℝ) / ed) * ((rn : ℝ) / rd) := by
    rw [show Real.exp x - Real.exp c = (Real.exp (x - c) - 1) * Real.exp c by
      rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel]]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have he := Real.abs_exp_sub_one_le (hdist.trans hρ)
    have hp := mul_le_mul (he.trans (by linarith)) hce (Real.exp_nonneg _) (by positivity :
      0 ≤ 2 * ((rn : ℝ) / rd))
    calc
      _ ≤ (2 * ((rn : ℝ) / rd)) * ((an : ℝ) / ad + (er : ℝ) / ed) := hp
      _ = _ := by ring
  change |Real.exp x - sfrac false an ad| ≤ _
  have hrad :
      ((((2 * (an * ed + er * ad)) * rn) + er * ad * rd : ℕ) : ℝ) /
        ((ad * ed * rd : ℕ) : ℝ) =
      2 * ((an : ℝ) / ad + (er : ℝ) / ed) * ((rn : ℝ) / rd) + (er : ℝ) / ed := by
    push_cast
    field_simp
  rw [hrad]
  exact (abs_sub_le _ (Real.exp c) _).trans (add_le_add hmove hc)

meta def mkGridExpImageNear (r : RNear) (D : ℕ) : MetaM RNear := do
  let r ← recentreToBits ((2 * D).log2 + 16) r
  unless r.cd > 0 && r.rd > 0 && r.rn ≤ r.rd do
    throwError "exp image requires positive denominators and argument radius at most one"
  let (certificate, _, a, q, e, d) ← mkExpCert r.cn r.cd D (if r.neg then 2 else 1)
  let signEq := mkAppN (mkConst (if r.neg then ``exp_near_signed_neg else ``exp_near_signed_pos))
    #[natLitShared r.cn, natLitShared r.cd]
  let centerExp := mkRealFn ``Real.exp (mkSfracR r.neg r.cn r.cd)
  let certType ← inferType certificate
  let centerProof := mkAppN (mkConst ``Enclosure.Real.IsNear.of_eq)
    #[centerExp, certType.getAppArgs[0]!,
      toExpr false, natLitShared a, natLitShared q, natLitShared e, natLitShared d,
      signEq, certificate]
  let proof := mkAppN (mkConst ``exp_near_image)
    #[r.x, toExpr r.neg, natLitShared r.cn, natLitShared r.cd, natLitShared r.rn, natLitShared r.rd,
      natLitShared a, natLitShared q, natLitShared e, natLitShared d,
      r.proof, centerProof, BSN.reflBoolTrue, BSN.reflBoolTrue, BSN.reflBoolTrue, BSN.reflBoolTrue]
  renorm {
    proof
    x := mkRealFn ``Real.exp r.x
    neg := false
    cn := a
    cd := q
    rn := 2 * (a * d + e * q) * r.rn + e * q * r.rd
    rd := q * d * r.rd
  }

end FVLT.PhaseAwarePanels.FirstSample
