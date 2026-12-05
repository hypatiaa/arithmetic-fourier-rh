module

public import Enclosure.BinarySplit.Tactic.Enclosures
public meta import Enclosure.BinarySplit.Tactic.Enclosures

/-! Paired, kernel-checked complex Dirichlet power-sum blocks at the first sample. -/

@[expose] public section

open Lean Elab Term Meta BSN Enclosure
open scoped BigOperators

namespace FVLT.PhaseAwarePanels.FirstSampleShortSum

noncomputable def sampleHeight : ℝ := 12000701331193 / 4

noncomputable def directSample : ℂ := ⟨61 / 50, sampleHeight⟩

noncomputable def reflectedSample : ℂ := ⟨-11 / 50, sampleHeight⟩

noncomputable def rsSum (s : ℂ) (N : ℕ) : ℂ := ∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-s)

def rsN : ℕ := 691008

noncomputable def directSumCenter : ℂ := ⟨0.5875442868327698, 0.0983657933600666⟩

noncomputable def reflectedSumCenter : ℂ := ⟨6911.4771857970743943, 569.5581463677182702⟩

def directDisk : Prop := ‖rsSum directSample rsN - directSumCenter‖ ≤ (1 / 10^13 : ℝ)

def reflectedDisk : Prop := ‖rsSum reflectedSample rsN - reflectedSumCenter‖ ≤ (1 / 10^13 : ℝ)

noncomputable def amplitude (n : ℕ) : ℝ := (n : ℝ) ^ (11 / 50 : ℝ)

noncomputable def phase (n : ℕ) : ℝ :=
  sfrac false 12000701331193 4 * Real.log (sfrac false n 1)

noncomputable def component (reflected imag : Bool) (n : ℕ) : ℝ :=
  (if reflected then amplitude n else (sfrac false n 1 * amplitude n)⁻¹) *
    (if imag then -Real.sin (phase n) else Real.cos (phase n))

private theorem amplitude_power (n : ℕ) : amplitude n ^ (50 : ℕ) = (n : ℝ) ^ (11 : ℕ) := by
  unfold amplitude
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  rw [show (11 / 50 : ℝ) * (50 : ℕ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Check a proposed enclosure of the fractional power using only integer powers. -/
theorem amplitude_near (n Q a : ℕ) (hQ : Nat.ble 1 Q = true)
    (hlo : Nat.ble (a ^ 50) (n ^ 11 * Q ^ 50) = true)
    (hhi : Nat.ble (n ^ 11 * Q ^ 50) ((a + 1) ^ 50) = true) :
    Real.IsNear (amplitude n) false (a + (a + 1)) (2 * Q) 1 (2 * Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast Nat.ble_eq.mp hQ
  have hA : 0 ≤ amplitude n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hl : (a : ℝ) / Q ≤ amplitude n := by
    apply (pow_le_pow_iff_left₀ (by positivity) hA (by decide : (50 : ℕ) ≠ 0)).mp
    rw [amplitude_power, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast Nat.ble_eq.mp hlo
  have hu : amplitude n ≤ ((a + 1 : ℕ) : ℝ) / Q := by
    apply (pow_le_pow_iff_left₀ hA (by positivity) (by decide : (50 : ℕ) ≠ 0)).mp
    rw [amplitude_power, div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.ble_eq.mp hhi
  simpa only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_sub_cancel_left] using
    (Real.IsNear.of_endpoints (z := amplitude n) (a := a) (b := a + 1) (Q := Q) hQ hl hu)

private theorem component_eq (n : ℕ) (hn : 1 ≤ n) (r i : Bool) :
    component r i n =
      if i then ((n : ℂ) ^ (-(if r then reflectedSample else directSample))).im
      else ((n : ℂ) ^ (-(if r then reflectedSample else directSample))).re := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnR.le).symm
  have hA : ((n : ℝ) * amplitude n)⁻¹ = (n : ℝ) ^ (-(61 / 50 : ℝ)) := by
    rw [Real.rpow_neg hnR.le, show (61 / 50 : ℝ) = 1 + 11 / 50 by norm_num,
      Real.rpow_add hnR, Real.rpow_one, amplitude]
  have harg : Real.log (n : ℝ) * (-sampleHeight) = -phase n := by
    simp [phase, sampleHeight, sfrac_false_div]
    ring
  have hparts (σ : ℝ) :
      ((n : ℂ) ^ (-(⟨σ, sampleHeight⟩ : ℂ))).re =
        (n : ℝ) ^ (-σ) * Real.cos (phase n) ∧
      ((n : ℂ) ^ (-(⟨σ, sampleHeight⟩ : ℂ))).im =
        (n : ℝ) ^ (-σ) * (-Real.sin (phase n)) := by
    simp only [Complex.cpow_def_of_ne_zero hnC, hlog, Complex.exp_re, Complex.exp_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, sub_zero, add_zero, harg, Real.cos_neg, Real.sin_neg,
      Real.rpow_def_of_pos hnR]
    exact ⟨trivial, trivial⟩
  cases r <;> cases i
  · simpa [component, sfrac_false_div, hA, directSample] using (hparts (61 / 50)).1.symm
  · simpa [component, sfrac_false_div, hA, directSample] using (hparts (61 / 50)).2.symm
  · convert (hparts (-11 / 50)).1.symm using 1 <;> norm_num [component, amplitude, reflectedSample]
  · convert (hparts (-11 / 50)).2.symm using 1 <;> norm_num [component, amplitude, reflectedSample]

/-- Integer search is used only to propose a witness for `amplitude_near`. -/
private meta partial def integerRoot50Loop (target guess : ℕ) : ℕ :=
  let next := (49 * guess + target / (guess ^ 49)) / 50
  if next ≥ guess then guess else integerRoot50Loop target next

private meta def integerRoot50 (target : ℕ) : ℕ :=
  integerRoot50Loop target (2 ^ ((target.log2 + 50) / 50))

private meta def amplitudeNear (n Q : ℕ) : MetaM RNear := do
  let target := n ^ 11 * Q ^ 50
  let a := integerRoot50 target
  unless a ^ 50 ≤ target && target ≤ (a + 1) ^ 50 do
    throwError "invalid fractional-power witness at n={n}"
  let proof := mkAppN (mkConst ``amplitude_near)
    #[natLitShared n, natLitShared Q, natLitShared a, BSN.reflBoolTrue, BSN.reflBoolTrue,
      BSN.reflBoolTrue]
  return {
    proof := proof
    x := mkApp (mkConst ``amplitude) (natLitShared n)
    neg := false
    cn := a + (a + 1)
    cd := 2 * Q
    rn := 1
    rd := 2 * Q }

private meta def componentsNear (n D : ℕ) : MetaM (Array RNear) := do
  let logD := D * 10^15
  let ln ← mkLogNearOf n 1 logD logD
  let arg ← mulNear (← mkConstNear 12000701331193 4) ln
  let cosine ← mkCosImageNear arg D
  let minusSine ← negNear (← mkSinImageNear arg D)
  let a ← amplitudeNear n (D * 16)
  let direct ← mkInvImageNear (← mulNear (← mkConstNear n 1) a) D
  return #[← mulNear direct cosine, ← mulNear direct minusSine,
    ← mulNear a cosine, ← mulNear a minusSine]

private meta def componentExpr (k : ℕ) : Expr :=
  mkApp2 (mkConst ``component) (toExpr (decide (2 ≤ k))) (toExpr (decide (k % 2 = 1)))

private meta def pairProofs (proofs : Array Expr) : MetaM Expr := do
  let reflected ← mkAppM ``And.intro #[proofs[2]!, proofs[3]!]
  let rest ← mkAppM ``And.intro #[proofs[1]!, reflected]
  mkAppM ``And.intro #[proofs[0]!, rest]

/-- Build a rectangle for both sums on `[lo, hi)`, sharing the phase and power certificates. -/
elab "pairedShortSumNear% " lo:num hi:num prec:num : term => do
  let (a, b, D) := (lo.getNat, hi.getNat, prec.getNat)
  unless 1 ≤ a && a < b && 1 ≤ D do throwError "invalid paired sum block"
  let mut vals := #[]
  for n in [a:b] do
    vals := vals.push (← componentsNear n D)
  let mut proofs : Array Expr := #[]
  for k in [0:4] do
    let f := componentExpr k
    let v ← mkFinsetIcoSumNear (fun n => do
      let some row := vals[n-a]? | throwError "missing paired sum row at n={n}"
      let some value := row[k]? | throwError "missing paired sum component {k} at n={n}"
      pure value) f a b
    proofs := proofs.push v.proof
  pairProofs proofs

private meta def unpackNear (proof : Expr) : MetaM RNear := do
  let ty ← instantiateMVars (← inferType proof)
  let_expr Enclosure.Real.IsNear x neg cn cd rn rd := ty
    | throwError "expected a paired short-sum enclosure, got {ty}"
  let neg ← whnf neg
  return {
    proof := proof
    x := x
    neg := neg.isConstOf ``Bool.true
    cn := ← BSN.evalNat cn
    cd := ← BSN.evalNat cd
    rn := ← BSN.evalNat rn
    rd := ← BSN.evalNat rd }

private meta def unpackPair (proof : Expr) : MetaM (Array RNear) := do
  let mut tail := proof
  let mut vals := #[]
  for _ in [0:3] do
    vals := vals.push (← unpackNear (← mkAppM ``And.left #[tail]))
    tail ← mkAppM ``And.right #[tail]
  return vals.push (← unpackNear tail)

/-- Merge two adjacent paired rectangles without re-evaluating their terms. -/
elab "joinPairedShortSumNear% " lo:num mid:num hi:num lhs:ident rhs:ident : term => do
  let (a, m, b) := (lo.getNat, mid.getNat, hi.getNat)
  unless a < m && m < b do throwError "invalid paired sum partition"
  let lv ← unpackPair (← elabTerm lhs none)
  let rv ← unpackPair (← elabTerm rhs none)
  let mut proofs : Array Expr := #[]
  for k in [0:4] do
    let some l := lv[k]? | throwError "missing left component {k}"
    let some r := rv[k]? | throwError "missing right component {k}"
    let f := componentExpr k
    let eqProof := mkAppN (mkConst ``Enclosure.sum_Ico_consec_real)
      #[f, natLitShared a, natLitShared m, natLitShared b, BSN.reflBoolTrue, BSN.reflBoolTrue]
    let result ← ofEqNear (mkFinsetIcoSumE f a b) eqProof (← addNear l r)
    proofs := proofs.push result.proof
  pairProofs proofs

private theorem component_full (r i : Bool) :
    (∑ n ∈ Finset.Ico 1 691009, component r i n) =
      if i then (rsSum (if r then reflectedSample else directSample) rsN).im
      else (rsSum (if r then reflectedSample else directSample) rsN).re := by
  have hi : Finset.Ico 1 691009 = Finset.Icc 1 rsN := by
    rw [show (691009 : ℕ) = rsN + 1 by norm_num [rsN], Finset.Ico_add_one_right_eq_Icc]
  rw [hi, rsSum]
  cases i
  · rw [ite_eq_right (by decide : ¬ false = true), Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [component_eq n (Finset.mem_Icc.mp hn).1 r false, ite_eq_right (by decide : ¬ false = true)]
  · rw [ite_eq_left rfl, Complex.im_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [component_eq n (Finset.mem_Icc.mp hn).1 r true, ite_eq_left rfl]

/-- Two complex disk bounds from four component estimates at the full cutoff. -/
theorem disks_of_components
    (h0 : |(∑ n ∈ Finset.Ico 1 691009, component false false n) - 5875442868327698 / 10^16| ≤ 1 / 20000000000000)
    (h1 : |(∑ n ∈ Finset.Ico 1 691009, component false true n) - 983657933600666 / 10^16| ≤ 1 / 20000000000000)
    (h2 : |(∑ n ∈ Finset.Ico 1 691009, component true false n) - 69114771857970743943 / 10^16| ≤ 1 / 20000000000000)
    (h3 : |(∑ n ∈ Finset.Ico 1 691009, component true true n) - 5695581463677182702 / 10^16| ≤ 1 / 20000000000000) :
    directDisk ∧ reflectedDisk := by
  rw [component_full] at h0 h1 h2 h3
  simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1 h2 h3
  constructor
  · unfold directDisk
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (by simp only [Complex.sub_re, Complex.sub_im]; norm_num [directSumCenter] at *; linarith)
  · unfold reflectedDisk
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (by simp only [Complex.sub_re, Complex.sub_im]; norm_num [reflectedSumCenter] at *; linarith)

/-- Check the full paired rectangle against the fixed disk centers. -/
elab "pairedShortSumDisks% " proof:ident : term => do
  let near ← unpackPair (← elabTerm proof none)
  let qs := #[5875442868327698, 983657933600666, 69114771857970743943, 5695581463677182702]
  let eps := mkCastDivR 1 20000000000000
  let mut proofs := #[]
  for k in [0:4] do
    let some r := near[k]? | throwError "missing full paired component {k}"
    let q := mkCastDivR qs[k]! (10^16)
    proofs := proofs.push (← mkVerifyLe `pairedShortSumDisks r.x q eps r.proof
      r.neg r.cn r.cd r.rn r.rd)
  return mkAppN (mkConst ``disks_of_components) proofs

/-- Infer a certificate's type and export only its opaque theorem interface. -/
elab "paired_short_sum_theorem " name:ident " := " body:term : command =>
  Lean.Elab.Command.liftTermElabM do
    let value ← instantiateMVars (← elabTermAndSynthesize body none)
    let type ← instantiateMVars (← inferType value)
    let declName := (← getCurrNamespace) ++ name.getId
    Lean.addDecl (.thmDecl { name := declName, levelParams := [], type := type, value := value })

end FVLT.PhaseAwarePanels.FirstSampleShortSum
