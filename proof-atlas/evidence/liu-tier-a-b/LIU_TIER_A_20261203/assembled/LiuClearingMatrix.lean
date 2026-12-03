import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LiuCompletionSupport
import PartVIClosure
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef

-- Source section: LiuClearingMatrix.lean
/-!
# The least-valuation column operations of Liu §22.3

A valuation ring suffices, so the argument also applies after extending
the finite local coefficient ring. The rows are the actual coordinates
or successive covectors to be cleared.
-/

open scoped BigOperators Matrix

namespace LiuCompletion

private theorem exists_dvd_row
    {R J : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    (x : J → R) (s : Finset J) (hs : s.Nonempty) :
    ∃ j ∈ s, ∀ k ∈ s, x j ∣ x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases h : s.Nonempty
    · obtain ⟨j, hj, hjMin⟩ := ih h
      rcases ValuationRing.dvd_total (x a) (x j) with haj | hja
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact dvd_refl _
        · exact haj.trans (hjMin k hk)
      · refine ⟨j, Finset.mem_insert_of_mem hj, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hja
        · exact hjMin k hk
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      refine ⟨a, by simp, ?_⟩
      intro k hk
      have hka : k = a := by simpa using hk
      subst k
      exact dvd_refl _

/-- Clear one row using an integral column map with nonzero determinant
dividing the required row divisor. A zero row takes the identity map. -/
theorem clear_one_row
    {R J : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Fintype J] [DecidableEq J] (x : J → R) (d : R) (hd : d ≠ 0) :
    ∃ C : Matrix J J R, C.det ≠ 0 ∧ C.det ∣ d ∧ ∀ k, d ∣ (x ᵥ* C) k := by
  classical
  by_cases hx : x = 0
  · subst x
    exact ⟨1, by simp, by simp, fun k => by simp⟩
  have hn : (Finset.univ : Finset J).Nonempty := by
    by_contra hh
    apply hx
    funext k
    exact (hh ⟨k, Finset.mem_univ k⟩).elim
  obtain ⟨j, _, hj⟩ := exists_dvd_row x Finset.univ hn
  choose q hq using (fun k => hj k (Finset.mem_univ k))
  let coeff (k : J) := if k = j then d else -(q k)
  let C := (1 : Matrix J J R).updateRow j coeff
  have hsum : (∑ k : J, coeff k • (1 : Matrix J J R) k) = coeff := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, Matrix.one_apply, mul_ite]
  have hdet : C.det = d := by
    dsimp only [C]
    rw [← hsum, Matrix.det_updateRow_sum]
    simp [coeff]
  refine ⟨C, by simpa only [hdet] using hd, by simp [hdet], ?_⟩
  have hentry (i k : J) : C i k =
      (1 : Matrix J J R) i k +
        if i = j then coeff k - (1 : Matrix J J R) j k else 0 := by
    by_cases hi : i = j
    · subst i
      simp [C]
    · simp [C, Matrix.updateRow_apply, hi]
  intro k
  have hmul : (x ᵥ* C) k =
      x k + x j * (coeff k - (1 : Matrix J J R) j k) := by
    simp [Matrix.vecMul, dotProduct, hentry, mul_add, Finset.sum_add_distrib,
      Matrix.one_apply, mul_ite]
  rw [hmul]
  by_cases hk : k = j
  · subst k
    refine ⟨x j, ?_⟩
    simp [coeff]
    ring
  · have hzero : x k + x j * (coeff k - (1 : Matrix J J R) j k) = 0 := by
      rw [hq k]
      simp [coeff, hk, Ne.symm hk]
    rw [hzero]
    exact dvd_zero _

/-- Clear a finite set of constrained rows by the same column matrix.
The determinant divides the product of all the row divisors. This gives
the required valuation bound at a coefficient place. -/
theorem clear_finite_rows
    {R I J : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Fintype J] [DecidableEq J] (A : Matrix I J R)
    (s : Finset I) (d : I → R) (hd : ∀ i ∈ s, d i ≠ 0) :
    ∃ C : Matrix J J R, C.det ≠ 0 ∧ C.det ∣ (∏ i ∈ s, d i) ∧
      ∀ i ∈ s, ∀ k, d i ∣ (A * C) i k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hC, hCd, hCs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    obtain ⟨E, hE, hEd, hEs⟩ := clear_one_row ((A * C) i) (d i)
      (hd i (Finset.mem_insert_self _ _))
    refine ⟨C * E, by rw [Matrix.det_mul]; exact mul_ne_zero hC hE, ?_, ?_⟩
    · rw [Matrix.det_mul, Finset.prod_insert hi]
      exact mul_comm (d i) _ ▸ mul_dvd_mul hCd hEd
    · intro j hj k
      rw [← Matrix.mul_assoc]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · change d j ∣ (((A * C) j) ᵥ* E) k
        exact hEs k
      · rw [Matrix.mul_apply]
        exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (hCs j hj l) _

/-- The same matrix satisfies the sum of row valuation costs for every
nonnegative additive valuation on nonzero ring elements. -/
theorem clear_finite_rows_with_cost
    {R I J : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Fintype J] [DecidableEq J] (A : Matrix I J R)
    (s : Finset I) (d : I → R) (hd : ∀ i ∈ s, d i ≠ 0)
    (v : R → ℝ) (hv₁ : v 1 = 0) (hv₀ : ∀ x, x ≠ 0 → 0 ≤ v x)
    (hv_mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) :
    ∃ C : Matrix J J R, C.det ≠ 0 ∧ v C.det ≤ (∑ i ∈ s, v (d i)) ∧
      ∀ i ∈ s, ∀ k, d i ∣ (A * C) i k := by
  classical
  obtain ⟨C, hC, hDiv, hRows⟩ := clear_finite_rows A s d hd
  refine ⟨C, hC, ?_, hRows⟩
  obtain ⟨a, ha⟩ := hDiv
  have hProd : (∏ i ∈ s, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hd
  have ha₀ : a ≠ 0 := by
    intro ha'
    apply hProd
    simp [ha, ha']
  have hvProd (t : Finset I) (ht : ∀ i ∈ t, d i ≠ 0) :
      v (∏ i ∈ t, d i) = ∑ i ∈ t, v (d i) := by
    induction t using Finset.induction_on with
    | empty => simpa using hv₁
    | @insert i t hi ih =>
      have hsub : ∀ j ∈ t, d j ≠ 0 := fun j hj => ht j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        hv_mul _ _ (ht i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hsub),
        ih hsub]
  rw [← hvProd s hd, ha, hv_mul _ _ hC ha₀]
  exact le_add_of_nonneg_right (hv₀ a ha₀)

end LiuCompletion

#print axioms LiuCompletion.clear_one_row
#print axioms LiuCompletion.clear_finite_rows
#print axioms LiuCompletion.clear_finite_rows_with_cost

-- Source section: LiuMixedArchEmbedding.lean
open scoped Matrix

namespace LiuTierA

/-- The conjugate embedding of a coefficient automorphism on an entry.
This is the left side of the mixed Gram matrix in Liu §23. -/
def conjugateEmbedding {F : Type*} [Field F] [StarRing F] (σ : F ≃+* F) (x : F) : F :=
  star (σ (star x))

/-- Applying an automorphism to a Gram determinant transports the metric and acts
on the two lists through conjugate coefficient embeddings. -/
theorem map_metric_gram_mixed_det
    {F I J : Type*} [Field F] [StarRing F]
    [Fintype I] [Fintype J] [DecidableEq J]
    (σ : F ≃+* F) (metric : Matrix I I F) (T : Matrix I J F) :
    σ (Tᴴ * metric * T).det =
      ((T.map (conjugateEmbedding σ))ᴴ * metric.map σ * T.map σ).det := by
  have hd := σ.toRingHom.map_det (Tᴴ * metric * T)
  change σ (Tᴴ * metric * T).det = ((Tᴴ * metric * T).map σ).det at hd
  have hleft : Tᴴ.map σ = (T.map (conjugateEmbedding σ))ᴴ := by
    ext i j
    change σ (star (T j i)) = star (star (σ (star (T j i))))
    exact (star_star _).symm
  rw [hd, Matrix.map_mul, Matrix.map_mul, hleft]

end LiuTierA

#print axioms LiuTierA.map_metric_gram_mixed_det

-- Source section: LiuMixedGramProduct.lean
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

-- Source section: LiuRowGaugeAdapter.lean
/-! The row conditions at one coefficient place give the common unscaled
clearing matrix used by Proposition 7.10. -/

open scoped BigOperators

namespace LiuTierA

/-- Transfer one integral row-clearing matrix to the coefficient field.
The row-to-gauge implication uses the same rows for every allowed twist. -/
theorem localClearing_of_rows
    {R I J V Twist : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
    (A : Matrix I J R) (s : Finset I) (d : I → R) (hd : ∀ i ∈ s, d i ≠ 0)
    (ι : R →+* ℂ) (hι : Function.Injective ι) (integralCoeff : Subring ℂ)
    (hIntegral : ∀ x, ι x ∈ integralCoeff)
    (v : R → ℝ) (valuation : ℂ → ℝ) (hValuation : ∀ x, valuation (ι x) = v x)
    (hv₁ : v 1 = 0) (hv₀ : ∀ x, x ≠ 0 → 0 ≤ v x)
    (hvMul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    {cost bound : ℝ} (hBudget : (∑ i ∈ s, v (d i)) ≤ cost)
    {Coord : Twist → Type*} (allowed : Twist → Prop)
    (theta : (ξ : Twist) → V →ₗ[ℂ] (Coord ξ → ℂ)) (y : J → V)
    (gauge : (ξ : Twist) → (Coord ξ → ℂ) → ℝ)
    (hGauge : ∀ (C : Matrix J J R) (j : J), (∀ i ∈ s, d i ∣ (A * C) i j) →
      ∀ ξ, allowed ξ → gauge ξ (clearedColumn (theta ξ) y (ι.mapMatrix C) j) ≤ bound) :
    ∃ C : Matrix J J ℂ, (∀ i j, C i j ∈ integralCoeff) ∧
      C.det ≠ 0 ∧ valuation C.det ≤ cost ∧
      ∀ ξ, allowed ξ → ∀ j, gauge ξ (clearedColumn (theta ξ) y C j) ≤ bound := by
  obtain ⟨C, hDet, hCost, hRows⟩ :=
    LiuCompletion.clear_finite_rows_with_cost A s d hd v hv₁ hv₀ hvMul
  refine ⟨ι.mapMatrix C, fun i j => hIntegral (C i j), ?_, ?_, ?_⟩
  · rw [← ι.map_det]
    exact fun h => hDet (hι (h.trans ι.map_zero.symm))
  · rw [← ι.map_det, hValuation]
    exact hCost.trans hBudget
  · intro ξ hξ j
    exact hGauge C j (fun i hi => hRows i hi j) ξ hξ

end LiuTierA

#print axioms LiuTierA.localClearing_of_rows

-- Source section: LiuTupleCompletionAdapter.lean
/-!
# Liu's determinant estimate on the original tuple

The tuple and its complement are fixed before any comparison lift or coefficient place
is selected. The analytic and arithmetic inputs apply to that one completion.
-/

open scoped BigOperators Matrix ComplexOrder
open Set

noncomputable section

namespace LiuTierA

open MixedGram

/-- Reindex the shared completion with the original tuple in the first block. Every added
vector is drawn from the prescribed spanning set, and all comparison lifts see this basis. -/
theorem shared_tuple_completion
    {V J Twist : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Fintype J]
    {Coord : Twist → Type*}
    (y : J → V) (hy : LinearIndependent ℂ y) (Z : Set V)
    (hZ : ⊤ ≤ Submodule.span ℂ Z)
    (theta : (ξ : Twist) → V →ₗ[ℂ] (Coord ξ → ℂ))
    (hInjective : ∀ ξ, Function.Injective (theta ξ)) :
    ∃ z : Fin (Module.finrank ℂ V - Fintype.card J) → V,
      (∀ j, z j ∈ Z) ∧
      (∃ B : Module.Basis (J ⊕ Fin (Module.finrank ℂ V - Fintype.card J)) ℂ V,
        ∀ j, B j = Sum.elim y z j) ∧
      ∀ ξ, LinearIndependent ℂ (fun j => theta ξ (Sum.elim y z j)) := by
  classical
  obtain ⟨S, hyS, hZS, B, hBS, _⟩ :=
    LiuCompletion.shared_completion y hy Z hZ (fun _ : Unit => (LinearMap.id : V →ₗ[ℂ] V))
      (fun _ => Function.injective_id)
  let pick (j : J) : S := ⟨y j, hyS ⟨j, rfl⟩⟩
  have hpick : Function.Injective pick := fun _ _ h => hy.injective (congrArg Subtype.val h)
  let K := ↥((Set.range pick)ᶜ)
  let _ : Finite S := Module.Finite.finite_basis B
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype K := Fintype.ofFinite K
  let e : J ⊕ K ≃ S :=
    (Equiv.sumCongr (Equiv.ofInjective pick hpick) (Equiv.refl K)).trans
      (Equiv.Set.sumCompl (Set.range pick))
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sum, ← Module.finrank_eq_card_basis B] at hcard
  let eK : Fin (Module.finrank ℂ V - Fintype.card J) ≃ K :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← hcard]; omega)
  let join := (Equiv.sumCongr (Equiv.refl J) eK).trans e
  let z := fun j => B ((eK j).1)
  let w := B.reindex join.symm
  have hw (j) : w j = Sum.elim y z j := by
    change B.reindex join.symm j = Sum.elim y z j
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    cases j with
    | inl j =>
      change B (pick j) = y j
      exact hBS (pick j)
    | inr j => rfl
  refine ⟨z, ?_, ⟨w, hw⟩, ?_⟩
  · intro j
    change B ((eK j).1) ∈ Z
    rw [hBS]
    apply hZS
    refine ⟨((eK j).1).2, ?_⟩
    rintro ⟨i, hi⟩
    exact (eK j).2 ⟨i, Subtype.ext hi⟩
  · intro ξ
    have hLift := w.linearIndependent.map' (theta ξ) (LinearMap.ker_eq_bot.mpr (hInjective ξ))
    change LinearIndependent ℂ (fun j => theta ξ (w j)) at hLift
    simpa only [hw] using hLift

section Gram

variable {I J K Q V : Type*} [AddCommGroup V] [Module ℂ V]

private def columns (u : Q → I → ℂ) : Matrix I Q ℂ := fun i j => u j i

/-- The coordinate Hermitian form evaluated on a pair of columns. -/
def coordinatePairing [Fintype I] (metric : Matrix I I ℂ) (x y : I → ℂ) : ℂ :=
  (star x) ⬝ᵥ (metric *ᵥ y)

/-- The lifted Gram matrix evaluated with the chosen coordinate metric. -/
def coordinateGram [Fintype I] (metric : Matrix I I ℂ) (u : Q → I → ℂ) : Matrix Q Q ℂ :=
  (columns u)ᴴ * metric * columns u

private theorem mixed_entry [Fintype I] (metric : Matrix I I ℂ)
    (A B : Matrix I Q ℂ) (i j : Q) :
    (Aᴴ * metric * B) i j = coordinatePairing metric (fun r => A r i) (fun r => B r j) := by
  rw [Matrix.mul_assoc]
  simp [coordinatePairing, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private theorem column_clearing [Fintype J] [Fintype K] [DecidableEq K]
    (theta : V →ₗ[ℂ] (I → ℂ)) (y : J → V) (z : K → V)
    (U : Matrix J J ℂ) (γ : ℂ) (q : J ⊕ K) :
    (fun r => (columns (fun j => theta (Sum.elim y z j)) * clearingBlock (K := K) U γ :
      Matrix I (J ⊕ K) ℂ) r q) =
      Sum.elim (clearedColumn theta y U) (fun j => γ • theta (z j)) q := by
  classical
  funext r
  cases q with
  | inl j =>
    simp [columns, clearingBlock, clearedColumn, Matrix.mul_apply, Fintype.sum_sum_type,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  | inr j =>
    simp [columns, clearingBlock, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_comm]

private theorem coordinateGram_det_ne_zero [Fintype I] [Fintype Q] [DecidableEq Q]
    (metric : Matrix I I ℂ) (hMetric : metric.PosDef) (u : Q → I → ℂ)
    (hu : LinearIndependent ℂ u) : (coordinateGram metric u).det ≠ 0 := by
  have hc : Function.Injective (columns u).mulVec := by
    intro a b h
    funext j
    refine Fintype.linearIndependent_iffₛ.mp hu a b ?_ j
    funext i
    simpa [Matrix.mulVec, columns, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using congrFun h i
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (hMetric.conjTranspose_mul_mul_same hc).isUnit).ne_zero

private theorem columns_change_basis [Fintype Q]
    (theta : V →ₗ[ℂ] (I → ℂ)) (reference : Module.Basis Q ℂ V) (w : Q → V) :
    columns (fun j => theta (w j)) =
      columns (fun j => theta (reference j)) * reference.toMatrix w := by
  ext i j
  have h := congrArg (fun v : V => theta v i) (reference.sum_repr (w j))
  simpa only [columns, Matrix.mul_apply, Module.Basis.toMatrix_apply, map_sum, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using h.symm

private theorem gram_det_change_basis [Fintype I] [Fintype Q] [DecidableEq Q]
    (theta : V →ₗ[ℂ] (I → ℂ)) (metric : Matrix I I ℂ)
    (reference : Module.Basis Q ℂ V) (w : Q → V) :
    (coordinateGram metric (fun j => theta (w j))).det =
      (coordinateGram metric (fun j => theta (reference j))).det *
        (star (reference.toMatrix w).det * (reference.toMatrix w).det) := by
  let U := reference.toMatrix w
  let A := columns (fun j => theta (reference j))
  rw [coordinateGram, columns_change_basis theta reference w]
  change ((A * U)ᴴ * metric * (A * U)).det = (Aᴴ * metric * A).det * (star U.det * U.det)
  have heq : (A * U)ᴴ * metric * (A * U) = Uᴴ * (Aᴴ * metric * A) * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  ring

end Gram

section Determinant

variable {V J Place Twist A L : Type*} [AddCommGroup V] [Module ℂ V]
  [Fintype J] [DecidableEq J] [Fintype A] [Fintype L]
variable {Coord : Twist → Type*} [∀ ξ, Fintype (Coord ξ)]

abbrev CompletionIndex (V J : Type*) [AddCommGroup V] [Module ℂ V] [Fintype J] :=
  Fin (Module.finrank ℂ V - Fintype.card J)

/-- A height estimate with one common multiplier and its archimedean and finite-place bounds. -/
structure TupleFamilyHeight (P : LogProductFormula ℂ A L) (value : L → ℂ) (bound : ℝ) where
  multiplier : ℂ
  multiplier_ne_zero : multiplier ≠ 0
  archBound : ℝ
  finiteBound : L → ℝ
  arch_le : ∀ a, (P.arch a).eval multiplier ≤ archBound
  finite_le : ∀ v, (P.localAbs v).eval (multiplier * value v) ≤ finiteBound v
  total_le : archBound + (∑ v, P.localWeight v * finiteBound v) ≤ bound

/-- The coefficient-place comparisons used by the logarithmic product formula. -/
structure TupleCoefficientPlaces (P : LogProductFormula ℂ A L) (place : L → Place)
    (prime : Place → ℕ) (conjugate : Place → Place) (valuation : Place → ℂ → ℝ)
    (integralCoeff : Place → Subring ℂ) : Prop where
  same_prime : ∀ κ, prime (conjugate κ) = prime κ
  conjugate_val : ∀ κ x, valuation κ (star x) = valuation (conjugate κ) x
  log_abs : ∀ v x, (P.localAbs v).eval x = -valuation (place v) x * Real.log (prime (place v))
  integral_log_le : ∀ v x, x ∈ integralCoeff (place v) → x ≠ 0 → (P.localAbs v).eval x ≤ 0
  fiber_weight_le : ∀ p,
    (∑ v ∈ Finset.univ.filter (fun v => prime (place v) = p), P.localWeight v) ≤ 1

variable (theta : (ξ : Twist) → V →ₗ[ℂ] (Coord ξ → ℂ))
variable (metric : (ξ : Twist) → Matrix (Coord ξ) (Coord ξ) ℂ)

/-- The lifted Gram determinant on a common reference basis. Its change-of-basis
factor cancels from the ratio, giving the same ratio as `det (Θξ* Θξ)`. -/
def referenceDet (reference : Module.Basis (J ⊕ CompletionIndex V J) ℂ V) (ξ : Twist) : ℂ :=
  (coordinateGram (metric ξ) (fun i => theta ξ (reference i))).det

/-- The actual untwisted or twisted Gram matrix of the selected completion. -/
def completedGram (y : J → V) (z : CompletionIndex V J → V) (ξ : Twist) :
    Matrix (J ⊕ CompletionIndex V J) (J ⊕ CompletionIndex V J) ℂ :=
  coordinateGram (metric ξ) (fun i => theta ξ (Sum.elim y z i))

/-- Transported determinant matrix with the conjugate automorphism on the left columns. -/
def transportedCompletedGram (y : J → V) (z : CompletionIndex V J → V) (ξ : Twist)
    (σ : ℂ ≃+* ℂ) : Matrix (J ⊕ CompletionIndex V J) (J ⊕ CompletionIndex V J) ℂ :=
  let T := columns (fun i => theta ξ (Sum.elim y z i))
  (T.map (conjugateEmbedding σ))ᴴ * (metric ξ).map σ * T.map σ

theorem map_completedGram_det (y : J → V) (z : CompletionIndex V J → V) (ξ : Twist)
    (σ : ℂ ≃+* ℂ) :
    σ (completedGram theta metric y z ξ).det = (transportedCompletedGram theta metric y z ξ σ).det :=
  map_metric_gram_mixed_det σ (metric ξ) (columns (fun i => theta ξ (Sum.elim y z i)))

/-- The mixed archimedean argument uses `σ` on one side of the Hermitian pairing and
`conj ∘ σ ∘ conj` on the other. This lemma converts its squared determinant bound to the
log scale, without identifying an arbitrary transported Gram matrix with a diagonal Gram. -/
theorem arch_log_of_mixed_bound (σ : ℂ ≃+* ℂ) {g : ℂ} (hg : g ≠ 0) {bound : ℝ}
    (hmixed : ‖σ g‖ ^ 2 ≤ Real.exp (2 * bound)) : Real.log ‖σ g‖ ≤ bound := by
  have hpos : 0 < ‖σ g‖ := norm_pos_iff.mpr (σ.map_ne_zero_iff.mpr hg)
  have h := Real.log_le_log (pow_pos hpos 2) hmixed
  rw [Real.log_pow, Real.log_exp] at h
  norm_num at h
  linarith

/-- The §23 inequality on the actual completion. The same twist is used at both coefficient
places, with the two matrices obtained from the index predicate on the original tuple. Both
height terms and the explicit product formula concern the determinants of these very lifts. -/
theorem completed_tuple_product_inequality
    (P : LogProductFormula ℂ A L) (place : L → Place)
    (prime : Place → ℕ) (conjugate : Place → Place) (valuation : Place → ℂ → ℝ)
    (integralCoeff : Place → Subring ℂ) (allowed : ℕ → Twist → Prop)
    (unitGauge : (κ : Place) → (ξ : Twist) → (Coord ξ → ℂ) → Prop)
    (hPlaces : TupleCoefficientPlaces P place prime conjugate valuation integralCoeff)
    (trivial : Twist) (twist : Place → Twist) (gamma : Place → ℂ)
    (hAllowed : ∀ κ, allowed (prime κ) (twist κ)) (hGamma : ∀ κ, gamma κ ≠ 0)
    (hMetric : ∀ ξ, (metric ξ).PosDef) (hInjective : ∀ ξ, Function.Injective (theta ξ))
    (reference : Module.Basis (J ⊕ CompletionIndex V J) ℂ V)
    (y : J → V) (z : CompletionIndex V J → V)
    (hBasis : ∃ B : Module.Basis (J ⊕ CompletionIndex V J) ℂ V, ∀ i, B i = Sum.elim y z i)
    (hShortLocal : ∀ κ j,
      unitGauge κ (twist κ) (gamma κ • theta (twist κ) (z j)) ∧
      unitGauge (conjugate κ) (twist κ) (gamma κ • theta (twist κ) (z j)))
    (hPair : ∀ κ x w, unitGauge (conjugate κ) (twist κ) x → unitGauge κ (twist κ) w →
      coordinatePairing (metric (twist κ)) x w ∈ integralCoeff κ)
    {c δ bshort jGamma jZ : ℝ}
    (hIndex : TupleClearing prime allowed integralCoeff valuation theta unitGauge y δ)
    (hArch : ∀ a, (P.arch a).eval (completedGram theta metric y z trivial).det ≤
      c + (Fintype.card (CompletionIndex V J) : ℝ) * bshort)
    (gammaHeight : TupleFamilyHeight P
      (fun v => (star (gamma (place v)) * gamma (place v))⁻¹) jGamma)
    (chainHeight : TupleFamilyHeight P
      (fun v => referenceDet theta metric reference trivial /
        referenceDet theta metric reference (twist (place v))) jZ)
    (hProduct : P.HoldsAt (gammaHeight.multiplier ^ Fintype.card (CompletionIndex V J) *
      chainHeight.multiplier * (completedGram theta metric y z trivial).det)) :
    0 ≤ c + 2 * δ + (Fintype.card (CompletionIndex V J) : ℝ) * (bshort + jGamma) + jZ := by
  classical
  obtain ⟨B, hB⟩ := hBasis
  obtain ⟨charge, hCharge, hBudget, hClear⟩ := hIndex
  choose U _hUIntegral hUDet hUCost hUGauge using hClear
  let G := completedGram theta metric y z
  let Z := referenceDet theta metric reference
  have hZ (ξ) : Z ξ ≠ 0 := coordinateGram_det_ne_zero _ (hMetric ξ) _
    (reference.linearIndependent.map' (theta ξ) (LinearMap.ker_eq_bot.mpr (hInjective ξ)))
  have hG (ξ) : (G ξ).det ≠ 0 := coordinateGram_det_ne_zero _ (hMetric ξ) _ (by
    have hLift := B.linearIndependent.map' (theta ξ) (LinearMap.ker_eq_bot.mpr (hInjective ξ))
    change LinearIndependent ℂ (fun j => theta ξ (B j)) at hLift
    simpa only [hB] using hLift)
  have hBothGauge (κ μ : Place) (hμ : μ = κ ∨ μ = conjugate κ) (q : J ⊕ CompletionIndex V J) :
      unitGauge μ (twist κ)
        (Sum.elim (clearedColumn (theta (twist κ)) y (U μ))
          (fun j => gamma κ • theta (twist κ) (z j)) q) := by
    rcases hμ with h | h
    · subst μ
      cases q with
      | inl j => exact hUGauge κ (twist κ) (hAllowed κ) j
      | inr j => exact (hShortLocal κ j).1
    · subst μ
      cases q with
      | inl j => exact hUGauge (conjugate κ) (twist κ) (by
          rw [hPlaces.same_prime κ]; exact hAllowed κ) j
      | inr j => exact (hShortLocal κ j).2
  let localData (v : L) : LocalClearing ℂ J (CompletionIndex V J) := {
    G := G (twist (place v))
    Ubar := U (conjugate (place v))
    U := U (place v)
    gamma := gamma (place v)
    Z := Z (twist (place v))
    integralRing := integralCoeff (place v)
    gamma_ne_zero := hGamma (place v)
    Z_ne_zero := hZ _
    Ubar_det_ne_zero := hUDet _
    U_det_ne_zero := hUDet _
    cleared_entries := by
      intro i j
      let κ := place v
      let X := columns (fun q => theta (twist κ) (Sum.elim y z q))
      let Cbar := clearingBlock (K := CompletionIndex V J) (U (conjugate κ)) (gamma κ)
      let C := clearingBlock (K := CompletionIndex V J) (U κ) (gamma κ)
      change (Cbarᴴ * (Xᴴ * metric (twist κ) * X) * C) i j ∈ integralCoeff κ
      have heq : Cbarᴴ * (Xᴴ * metric (twist κ) * X) * C =
          (X * Cbar)ᴴ * metric (twist κ) * (X * C) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [heq, mixed_entry]
      dsimp only [X, Cbar, C]
      rw [column_clearing, column_clearing]
      exact hPair κ _ _ (hBothGauge κ _ (Or.inr rfl) i) (hBothGauge κ _ (Or.inl rfl) j) }
  let q (v : L) := charge (prime (place v)) * Real.log (prime (place v))
  have hLeft (v : L) : -q v ≤ (P.localAbs v).eval (star (localData v).Ubar.det) := by
    apply log_det_charge (p := prime (place v)) (valuation := valuation (conjugate (place v)) _)
    · simpa only [localData, hPlaces.same_prime] using hUCost (conjugate (place v))
    · rw [hPlaces.log_abs, hPlaces.conjugate_val]
  have hRight (v : L) : -q v ≤ (P.localAbs v).eval (localData v).U.det :=
    log_det_charge (hUCost (place v)) (hPlaces.log_abs v _)
  have hRatio (v : L) : (G trivial).det = (localData v).G.det * (Z trivial / (localData v).Z) := by
    change (G trivial).det = (G (twist (place v))).det * (Z trivial / Z (twist (place v)))
    have hChange (ξ : Twist) : (G ξ).det =
        Z ξ * (star (reference.toMatrix (Sum.elim y z)).det * (reference.toMatrix (Sum.elim y z)).det) :=
      gram_det_change_basis (theta ξ) (metric ξ) reference (Sum.elim y z)
    rw [hChange trivial, hChange (twist (place v))]
    field_simp [hZ (twist (place v))]
  exact prop23_product_inequality P (G trivial) (hG trivial) localData (Z trivial)
    gammaHeight.multiplier chainHeight.multiplier gammaHeight.multiplier_ne_zero
    chainHeight.multiplier_ne_zero hRatio hProduct hPlaces.integral_log_le q
    gammaHeight.finiteBound chainHeight.finiteBound hLeft hRight gammaHeight.finite_le
    chainHeight.finite_le hArch gammaHeight.arch_le chainHeight.arch_le
    (weighted_prime_charge_le (prime ∘ place) P.localWeight charge hCharge hPlaces.fiber_weight_le hBudget)
    gammaHeight.total_le chainHeight.total_le

/-- Arithmetic inputs on one completed tuple. The product formula is at the single
nonzero scalar built from the two height multipliers and this tuple's untwisted determinant. -/
structure CompletionMeasurements
    (P : LogProductFormula ℂ A L) (place : L → Place)
    (prime : Place → ℕ) (conjugate : Place → Place) (valuation : Place → ℂ → ℝ)
    (integralCoeff : Place → Subring ℂ)
    (unitGauge : (κ : Place) → (ξ : Twist) → (Coord ξ → ℂ) → Prop)
    (trivial : Twist) (twist : Place → Twist) (gamma : Place → ℂ)
    (reference : Module.Basis (J ⊕ CompletionIndex V J) ℂ V)
    (y : J → V) (z : CompletionIndex V J → V) (c bshort jGamma jZ : ℝ) where
  places : TupleCoefficientPlaces P place prime conjugate valuation integralCoeff
  shortLocal : ∀ κ j,
    unitGauge κ (twist κ) (gamma κ • theta (twist κ) (z j)) ∧
    unitGauge (conjugate κ) (twist κ) (gamma κ • theta (twist κ) (z j))
  archEmbedding : A → ℂ ≃+* ℂ
  archLog : ∀ a x, (P.arch a).eval x = Real.log ‖archEmbedding a x‖
  archMixed : ∀ a,
    ‖(transportedCompletedGram theta metric y z trivial (archEmbedding a)).det‖ ^ 2 ≤
      Real.exp (2 * (c + (Fintype.card (CompletionIndex V J) : ℝ) * bshort))
  gammaHeight : TupleFamilyHeight P
    (fun v => (star (gamma (place v)) * gamma (place v))⁻¹) jGamma
  chainHeight : TupleFamilyHeight P
    (fun v => referenceDet theta metric reference trivial /
      referenceDet theta metric reference (twist (place v))) jZ
  product : P.HoldsAt (gammaHeight.multiplier ^ Fintype.card (CompletionIndex V J) *
    chainHeight.multiplier * (completedGram theta metric y z trivial).det)

/-- Proposition 5.2 on `y`. Construct the shared completion first, apply its arithmetic
certificates to the actual mixed determinant, then use §45 to absorb the completion loss. -/
theorem proposition5_2_on_tuple [Module.Finite ℂ V]
    (prime : Place → ℕ) (conjugate : Place → Place) (valuation : Place → ℂ → ℝ)
    (integralCoeff : Place → Subring ℂ) (allowed : ℕ → Twist → Prop)
    (unitGauge : (κ : Place) → (ξ : Twist) → (Coord ξ → ℂ) → Prop)
    (trivial : Twist) (twist : Place → Twist) (gamma : Place → ℂ)
    (hAllowed : ∀ κ, allowed (prime κ) (twist κ)) (hGamma : ∀ κ, gamma κ ≠ 0)
    (hMetric : ∀ ξ, (metric ξ).PosDef) (hInjective : ∀ ξ, Function.Injective (theta ξ))
    (reference : Module.Basis (J ⊕ CompletionIndex V J) ℂ V)
    (y : J → V) (hy : LinearIndependent ℂ y) (spanning : Set V)
    (hSpanning : ⊤ ≤ Submodule.span ℂ spanning)
    (hPair : ∀ κ x w, unitGauge (conjugate κ) (twist κ) x → unitGauge κ (twist κ) w →
      coordinatePairing (metric (twist κ)) x w ∈ integralCoeff κ)
    {c δ b x₁ jGamma jZ scaleA scaleL : ℝ}
    (hIndex : TupleClearing prime allowed integralCoeff valuation theta unitGauge y δ)
    (hRank : (1 - 4 / b ^ 2) * (Module.finrank ℂ V : ℝ) ≤ (Fintype.card J : ℝ))
    (hb : 128 ≤ b) (hx₁ : 1 ≤ x₁) (hxPow : x₁ ^ 4 ≤ b) (hbL : b ≤ scaleL)
    (hjGamma : jGamma ≤ b) (hjZ : jZ ≤ (Module.finrank ℂ V : ℝ) * (b + scaleL - scaleA))
    (hMeasurements : ∀ z : CompletionIndex V J → V, (∀ j, z j ∈ spanning) →
      (∀ ξ, LinearIndependent ℂ (fun j => theta ξ (Sum.elim y z j))) →
      ∃ (P : LogProductFormula ℂ A L) (place : L → Place),
        Nonempty (CompletionMeasurements theta metric P place prime conjugate valuation
          integralCoeff unitGauge trivial twist gamma reference y z c (2 * x₁ ^ 2 * b ^ 2) jGamma jZ)) :
    (Module.finrank ℂ V : ℝ) * (scaleA - 3 * scaleL) ≤ c + 2 * δ := by
  obtain ⟨z, hz, hBasis, hLiftBasis⟩ := shared_tuple_completion y hy spanning hSpanning theta hInjective
  obtain ⟨P, place, ⟨measurements⟩⟩ := hMeasurements z hz hLiftBasis
  have hArch (a : A) : (P.arch a).eval (completedGram theta metric y z trivial).det ≤
      c + (Fintype.card (CompletionIndex V J) : ℝ) * (2 * x₁ ^ 2 * b ^ 2) := by
    have hDet : (completedGram theta metric y z trivial).det ≠ 0 :=
      coordinateGram_det_ne_zero _ (hMetric trivial) _ (hLiftBasis trivial)
    rw [measurements.archLog]
    apply arch_log_of_mixed_bound _ hDet
    rw [map_completedGram_det]
    exact measurements.archMixed a
  have hprod := completed_tuple_product_inequality theta metric P place prime conjugate valuation
    integralCoeff allowed unitGauge measurements.places trivial twist gamma hAllowed hGamma
    hMetric hInjective reference y z hBasis measurements.shortLocal hPair hIndex hArch
    measurements.gammaHeight measurements.chainHeight measurements.product
  let D : ℝ := Module.finrank ℂ V
  let s : ℝ := Fintype.card (CompletionIndex V J)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hn : Fintype.card J ≤ Module.finrank ℂ V := hy.fintype_card_le_finrank
  have hs_eq : s = D - (Fintype.card J : ℝ) := by
    simp only [s, D, CompletionIndex, Fintype.card_fin, Nat.cast_sub hn]
  have hs_le : s ≤ 4 * D / b ^ 2 := by
    change (1 - 4 / b ^ 2) * D ≤ (Fintype.card J : ℝ) at hRank
    rw [show (1 - 4 / b ^ 2) * D = D - 4 * D / b ^ 2 by ring] at hRank
    rw [hs_eq]
    linarith only [hRank]
  have hshort := RHAssembly.PartVI.section_45_short_vector_bound hD hx₁ hb hxPow hs hs_le
  have hshort' : s * (2 * x₁ ^ 2 * b ^ 2 + jGamma) ≤ D * b :=
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hjGamma) hs).trans hshort
  have hbL' : D * b ≤ D * scaleL := mul_le_mul_of_nonneg_left hbL hD
  change 0 ≤ c + 2 * δ + s * (2 * x₁ ^ 2 * b ^ 2 + jGamma) + jZ at hprod
  change jZ ≤ D * (b + scaleL - scaleA) at hjZ
  change D * (scaleA - 3 * scaleL) ≤ c + 2 * δ
  nlinarith only [hprod, hshort', hjZ, hbL']

end Determinant

end LiuTierA

#print axioms LiuTierA.shared_tuple_completion
#print axioms LiuTierA.arch_log_of_mixed_bound
#print axioms LiuTierA.map_completedGram_det
#print axioms LiuTierA.completed_tuple_product_inequality
#print axioms LiuTierA.proposition5_2_on_tuple
