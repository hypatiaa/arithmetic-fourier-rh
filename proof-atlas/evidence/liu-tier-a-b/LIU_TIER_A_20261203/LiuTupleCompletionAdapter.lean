import LiuCompletionSupport
import LiuMixedArchEmbedding
import LiuMixedGramProduct
import LiuPrimeWeights
import LiuSemilinearAdapter
import PartVIClosure
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef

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
