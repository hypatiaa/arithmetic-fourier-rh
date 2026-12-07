import SingleAverageDecomposition
import IteratedAverageReduction
import MellinLandauClosure

/-! The assembled implication from the one remaining signed remainder to RH. -/

namespace MobiusBand

theorem iteratedResidual_one_eq_residual {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    iteratedResidual 1 x q = residual x q :=
  iteratedResidual_one hx hq

theorem iterated_mobius_small_products_log (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ B : ℕ,
      |∑ a ∈ Finset.Icc 1 B, ∑ b ∈ (Finset.Icc 1 B).filter
          (fun b ↦ a * b ≤ ⌊x ^ (1 - 1 / (2 * (m + 1 : ℕ)) : ℝ)⌋₊),
          (QuotientInterior.c a : ℝ) * (QuotientInterior.c b : ℝ) *
            iteratedResidual m x ((a * b : ℕ) : ℝ)| ≤
        C * Real.sqrt x * (1 + Real.log B) := by
  obtain ⟨C, hC, h⟩ := iterated_residual_small_products_log m
  exact ⟨C, hC, fun x hx B ↦ h x hx B _ abs_restricted_moebius_le_one⟩

/-- Only the explicit signed large-product bound is assumed. -/
theorem riemannHypothesis_of_avgMobiusOpen (h : avgMobiusOpen) : RiemannHypothesis :=
  riemannHypothesis_of_one_sided_averaged_mobius (upper_U_of_avgMobiusOpen h)

end MobiusBand
