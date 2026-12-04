import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Liu §23: mixed Gram determinants and the product inequality

The two clearing matrices act on the same comparison Gram matrix. The
archimedean and finite bounds are charged to one nonzero determinant,
multiplied by the two common height multipliers.
-/

open scoped BigOperators Matrix

namespace LiuTierA.MixedGram

variable {F J K A L : Type*} [Field F]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- A logarithmic absolute value, used only at nonzero arguments. -/
structure LogAbs (F : Type*) [Field F] where
  eval : F → ℝ
  one : eval 1 = 0
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → eval (x * y) = eval x + eval y

theorem LogAbs.pow (a : LogAbs F) {x : F} (hx : x ≠ 0) (s : ℕ) :
    a.eval (x ^ s) = (s : ℝ) * a.eval x := by
  induction s with
  | zero => simp [a.one]
  | succ s ih =>
      rw [pow_succ, a.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ]
      ring

variable [StarRing F] in
/-- The two matrices are chosen at conjugate places. The conjugated
matrix therefore contributes its conjugated determinant. -/
theorem det_cleared {I : Type*} [Fintype I] [DecidableEq I]
    (Cbar G C : Matrix I I F) :
    (Cbarᴴ * G * C).det = star Cbar.det * G.det * C.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]

def clearingBlock (U : Matrix J J F) (γ : F) : Matrix (J ⊕ K) (J ⊕ K) F :=
  Matrix.fromBlocks U 0 0 (γ • (1 : Matrix K K F))

theorem det_clearingBlock (U : Matrix J J F) (γ : F) :
    (clearingBlock (K := K) U γ).det = U.det * γ ^ Fintype.card K := by
  rw [clearingBlock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one]

variable [StarRing F] in
def clearedMatrix (Ubar U : Matrix J J F) (γ : F)
    (G : Matrix (J ⊕ K) (J ⊕ K) F) : Matrix (J ⊕ K) (J ⊕ K) F :=
  (clearingBlock Ubar γ)ᴴ * G * clearingBlock U γ

variable [StarRing F] in
theorem det_cleared_blocks (Ubar U : Matrix J J F) (γ : F)
    (G : Matrix (J ⊕ K) (J ⊕ K) F) :
    (clearedMatrix Ubar U γ G).det =
      star Ubar.det * ((star γ * γ) ^ Fintype.card K * G.det) * U.det := by
  rw [clearedMatrix, det_cleared, det_clearingBlock, det_clearingBlock, star_mul, star_pow, mul_pow]
  ring

theorem det_mem_of_entries {I : Type*} [Fintype I] [DecidableEq I]
    (R : Subring F) (G : Matrix I I F) (h : ∀ i j, G i j ∈ R) : G.det ∈ R := by
  let B : Matrix I I R := fun i j => ⟨G i j, h i j⟩
  have hmap : R.subtype.mapMatrix B = G := by
    ext i j
    rfl
  have hdet := R.subtype.map_det B
  rw [hmap] at hdet
  rw [← hdet]
  exact B.det.property

variable [StarRing F] in
/-- The finite-place bound for the determinant after clearing the (y)
columns and multiplying the (z) columns by the same `γ` on both sides. -/
theorem cleared_det_log_bound (a : LogAbs F) (R : Subring F)
    (hIntegral : ∀ x ∈ R, x ≠ 0 → a.eval x ≤ 0)
    (Ubar U : Matrix J J F) (γ : F) (G : Matrix (J ⊕ K) (J ⊕ K) F)
    (hγ : γ ≠ 0) (hG : G.det ≠ 0) (hUbar : Ubar.det ≠ 0) (hU : U.det ≠ 0)
    (hEntries : ∀ i j, clearedMatrix Ubar U γ G i j ∈ R)
    {charge : ℝ} (hLeft : -charge ≤ a.eval (star Ubar.det))
    (hRight : -charge ≤ a.eval U.det) :
    a.eval ((star γ * γ) ^ Fintype.card K * G.det) ≤ 2 * charge := by
  have hstarU : star Ubar.det ≠ 0 := star_ne_zero.mpr hUbar
  have hstarγ : star γ ≠ 0 := star_ne_zero.mpr hγ
  have hDet : (star γ * γ) ^ Fintype.card K * G.det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hstarγ hγ)) hG
  have hCleared : (clearedMatrix Ubar U γ G).det ≠ 0 := by
    rw [det_cleared_blocks]
    exact mul_ne_zero (mul_ne_zero hstarU hDet) hU
  have h := hIntegral _ (det_mem_of_entries R _ hEntries) hCleared
  rw [det_cleared_blocks, a.mul (mul_ne_zero hstarU hDet) hU, a.mul hstarU hDet] at h
  linarith

/-- One permitted twist evaluated at both sides of a coefficient pair. -/
structure LocalClearing (F J K : Type*) [Field F] [StarRing F]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] where
  G : Matrix (J ⊕ K) (J ⊕ K) F
  Ubar : Matrix J J F
  U : Matrix J J F
  gamma : F
  Z : F
  integralRing : Subring F
  gamma_ne_zero : gamma ≠ 0
  Z_ne_zero : Z ≠ 0
  Ubar_det_ne_zero : Ubar.det ≠ 0
  U_det_ne_zero : U.det ≠ 0
  cleared_entries : ∀ i j, clearedMatrix Ubar U gamma G i j ∈ integralRing

/-- Normalized finite product formula in logarithmic form. The place sets
contain the relevant support for the element at which it is evaluated. -/
structure LogProductFormula (F A L : Type*) [Field F] [Fintype A] [Fintype L] where
  arch : A → LogAbs F
  localAbs : L → LogAbs F
  archWeight : A → ℝ
  localWeight : L → ℝ
  archWeight_nonneg : ∀ v, 0 ≤ archWeight v
  localWeight_nonneg : ∀ v, 0 ≤ localWeight v
  archWeight_sum : ∑ v, archWeight v = 1

variable [Fintype A] [Fintype L]

/-- The product formula is supplied only for the individual field element
being measured. Its two weighted sums are retained explicitly. -/
def LogProductFormula.HoldsAt (P : LogProductFormula F A L) (x : F) : Prop :=
  (∑ v, P.archWeight v * (P.arch v).eval x) +
    (∑ v, P.localWeight v * (P.localAbs v).eval x) = 0

theorem LogProductFormula.nonnegative_of_bounds (P : LogProductFormula F A L)
    {x : F} (hProduct : P.HoldsAt x) {archBound localBound : ℝ}
    (hArch : ∀ v, (P.arch v).eval x ≤ archBound)
    (hLocal : (∑ v, P.localWeight v * (P.localAbs v).eval x) ≤ localBound) :
    0 ≤ archBound + localBound := by
  have ha : (∑ v, P.archWeight v * (P.arch v).eval x) ≤ archBound := by
    calc
      _ ≤ ∑ v, P.archWeight v * archBound :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hArch v) (P.archWeight_nonneg v)
      _ = archBound := by rw [← Finset.sum_mul, P.archWeight_sum, one_mul]
  unfold HoldsAt at hProduct
  linarith

variable [StarRing F] in
/-- Proposition 23.1 on a shared finite basis. The local ratio equation
identifies the comparison determinant with the same untwisted determinant
used by the archimedean bounds. The two height budgets use common
nonzero multipliers and the product formula is evaluated on their
product with that actual untwisted determinant. -/
theorem prop23_product_inequality
    (P : LogProductFormula F A L) (G1 : Matrix (J ⊕ K) (J ⊕ K) F)
    (hG1 : G1.det ≠ 0) (localData : L → LocalClearing F J K)
    (Z1 gammaMultiplier ratioMultiplier : F)
    (hGammaMultiplier : gammaMultiplier ≠ 0) (hRatioMultiplier : ratioMultiplier ≠ 0)
    (hRatio : ∀ v, G1.det = (localData v).G.det * (Z1 / (localData v).Z))
    (hProduct : P.HoldsAt (gammaMultiplier ^ Fintype.card K * ratioMultiplier * G1.det))
    (hIntegral : ∀ v x, x ∈ (localData v).integralRing → x ≠ 0 → (P.localAbs v).eval x ≤ 0)
    (charge gammaCharge ratioCharge : L → ℝ)
    (hLeft : ∀ v, -charge v ≤ (P.localAbs v).eval (star (localData v).Ubar.det))
    (hRight : ∀ v, -charge v ≤ (P.localAbs v).eval (localData v).U.det)
    (hGammaLocal : ∀ v,
      (P.localAbs v).eval (gammaMultiplier * (star (localData v).gamma * (localData v).gamma)⁻¹)
        ≤ gammaCharge v)
    (hRatioLocal : ∀ v,
      (P.localAbs v).eval (ratioMultiplier * (Z1 / (localData v).Z)) ≤ ratioCharge v)
    {c δ bshort jGamma jZ aGamma aZ : ℝ}
    (hArchG : ∀ v, (P.arch v).eval G1.det ≤ c + (Fintype.card K : ℝ) * bshort)
    (hArchGamma : ∀ v, (P.arch v).eval gammaMultiplier ≤ aGamma)
    (hArchZ : ∀ v, (P.arch v).eval ratioMultiplier ≤ aZ)
    (hCharge : (∑ v, P.localWeight v * charge v) ≤ δ)
    (hGammaBudget : aGamma + (∑ v, P.localWeight v * gammaCharge v) ≤ jGamma)
    (hRatioBudget : aZ + (∑ v, P.localWeight v * ratioCharge v) ≤ jZ) :
    0 ≤ c + 2 * δ + (Fintype.card K : ℝ) * (bshort + jGamma) + jZ := by
  let s : ℕ := Fintype.card K
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hArch : ∀ v, (P.arch v).eval (gammaMultiplier ^ s * ratioMultiplier * G1.det) ≤
      (s : ℝ) * aGamma + aZ + (c + (s : ℝ) * bshort) := by
    intro v
    rw [(P.arch v).mul (mul_ne_zero (pow_ne_zero _ hGammaMultiplier) hRatioMultiplier) hG1,
      (P.arch v).mul (pow_ne_zero _ hGammaMultiplier) hRatioMultiplier,
      (P.arch v).pow hGammaMultiplier]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hArchGamma v) hs) (hArchZ v))
      (hArchG v)
  have hLocal : ∀ v, (P.localAbs v).eval (gammaMultiplier ^ s * ratioMultiplier * G1.det) ≤
      2 * charge v + (s : ℝ) * gammaCharge v + ratioCharge v := by
    intro v
    let D := localData v
    let u := star D.gamma * D.gamma
    let r := Z1 / D.Z
    have hG : D.G.det ≠ 0 := by
      intro h
      exact hG1 ((hRatio v).trans (by change D.G.det * r = 0; rw [h, zero_mul]))
    have hr : r ≠ 0 := by
      intro h
      exact hG1 ((hRatio v).trans (by change D.G.det * r = 0; rw [h, mul_zero]))
    have hu : u ≠ 0 := mul_ne_zero (star_ne_zero.mpr D.gamma_ne_zero) D.gamma_ne_zero
    have hD₀ : u ^ s * D.G.det ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) hG
    have hD₁ : gammaMultiplier * u⁻¹ ≠ 0 := mul_ne_zero hGammaMultiplier (inv_ne_zero hu)
    have hD₂ : ratioMultiplier * r ≠ 0 := mul_ne_zero hRatioMultiplier hr
    have hRewrite :
        gammaMultiplier ^ s * ratioMultiplier * G1.det =
          (u ^ s * D.G.det) * (gammaMultiplier * u⁻¹) ^ s * (ratioMultiplier * r) := by
      rw [mul_pow gammaMultiplier u⁻¹ s, inv_pow u s]
      calc
        _ = gammaMultiplier ^ s * ratioMultiplier * (D.G.det * r) :=
          congrArg (fun x => gammaMultiplier ^ s * ratioMultiplier * x) (hRatio v)
        _ = (u ^ s * (u ^ s)⁻¹) *
            (gammaMultiplier ^ s * ratioMultiplier * (D.G.det * r)) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hu), one_mul]
        _ = (u ^ s * D.G.det) * (gammaMultiplier ^ s * (u ^ s)⁻¹) * (ratioMultiplier * r) := by
          ring
    rw [hRewrite, (P.localAbs v).mul (mul_ne_zero hD₀ (pow_ne_zero _ hD₁)) hD₂,
      (P.localAbs v).mul hD₀ (pow_ne_zero _ hD₁), (P.localAbs v).pow hD₁]
    exact add_le_add (add_le_add
      (cleared_det_log_bound (P.localAbs v) D.integralRing (hIntegral v) D.Ubar D.U D.gamma
        D.G D.gamma_ne_zero hG D.Ubar_det_ne_zero D.U_det_ne_zero D.cleared_entries
        (hLeft v) (hRight v))
      (mul_le_mul_of_nonneg_left (hGammaLocal v) hs)) (hRatioLocal v)
  have hFinite :
      (∑ v, P.localWeight v * (P.localAbs v).eval
        (gammaMultiplier ^ s * ratioMultiplier * G1.det)) ≤
      2 * δ + (s : ℝ) * (jGamma - aGamma) + (jZ - aZ) := by
    calc
      _ ≤ ∑ v, P.localWeight v * (2 * charge v + (s : ℝ) * gammaCharge v + ratioCharge v) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hLocal v) (P.localWeight_nonneg v)
      _ = ∑ v, (2 * (P.localWeight v * charge v) +
          (s : ℝ) * (P.localWeight v * gammaCharge v) +
          (P.localWeight v * ratioCharge v)) := by
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = 2 * (∑ v, P.localWeight v * charge v) +
          (s : ℝ) * (∑ v, P.localWeight v * gammaCharge v) +
          (∑ v, P.localWeight v * ratioCharge v) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hCharge (by norm_num))
          (mul_le_mul_of_nonneg_left (by linarith [hGammaBudget]) hs))
        (by linarith [hRatioBudget])
  have h := P.nonnegative_of_bounds hProduct hArch hFinite
  change 0 ≤ c + 2 * δ + (s : ℝ) * (bshort + jGamma) + jZ
  calc
    0 ≤ _ := h
    _ = _ := by ring

end LiuTierA.MixedGram

#print axioms LiuTierA.MixedGram.LogAbs.pow
#print axioms LiuTierA.MixedGram.det_cleared
#print axioms LiuTierA.MixedGram.det_clearingBlock
#print axioms LiuTierA.MixedGram.det_cleared_blocks
#print axioms LiuTierA.MixedGram.det_mem_of_entries
#print axioms LiuTierA.MixedGram.cleared_det_log_bound
#print axioms LiuTierA.MixedGram.LogProductFormula.nonnegative_of_bounds
#print axioms LiuTierA.MixedGram.prop23_product_inequality
