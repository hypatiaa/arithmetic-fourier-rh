import Verified
import QuotientPrimeSupply

open Filter

namespace QuotientPNT

/-- Unconditional prime supply in the two signed quotient families. -/
theorem eventually_both_families :
    ∀ᶠ B : ℕ in atTop,
      (B : ℝ) / (200 * Real.log B) ≤ (QuotientPrimeSupply.familyPrimes B 5).card ∧
      (B : ℝ) / (1400 * Real.log B) ≤ (QuotientPrimeSupply.familyPrimes B 35).card :=
  QuotientPrimeSupply.eventually_both_families
    RHConnections.SmoothedPrimeLimit.chebyshev_prime_number_theorem

end QuotientPNT
