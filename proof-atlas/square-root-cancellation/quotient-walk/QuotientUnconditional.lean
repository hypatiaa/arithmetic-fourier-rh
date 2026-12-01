import QuotientGrowth
import QuotientPNT

open Filter QuotientVariation

namespace QuotientUnconditional

/-- Both directions of the endpoint-class walk have large total movement. -/
theorem two_sided_variation :
    ∀ᶠ B : ℕ in atTop,
      (B : ℝ)^2/(1000 * Real.log B) ≤ downward B ∧
      (B : ℝ)^2/(3000 * Real.log B) ≤ upward B :=
  QuotientGrowth.of_prime_supply QuotientPNT.eventually_both_families

end QuotientUnconditional
