import LiuClearingMatrix
import LiuCompletionSupport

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
