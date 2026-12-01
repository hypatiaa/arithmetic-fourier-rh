import Verified
import QuotientLogWeight
import QuotientWindowLimit

open Filter QuotientRepayment

namespace QuotientRepaymentLimit

/-- The two fixed multiplicative windows have the same normalized
reciprocal-prime mass, independently of their common rescaling. -/
theorem reciprocal_window {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun B : ℕ => Real.log B * reciprocal B d) atTop (nhds (Real.log (6/5))) :=
  QuotientLogWeight.remove_log_weight hd
    (QuotientWindowLimit.tendsto_weighted
      RHConnections.SmoothedPrimeLimit.chebyshev_prime_number_theorem hd)

/-- Magnitudes of the actual 35p and 5p quotient-class contributions. -/
theorem repayment_ratio :
    Tendsto (fun B : ℕ => payment B 35 / payment B 5) atTop (nhds (3/7 : ℝ)) :=
  ratio_of_reciprocal_windows (Real.log_pos (by norm_num : 1 < (6/5 : ℝ))).ne'
    (reciprocal_window (by decide)) (reciprocal_window (by decide))

end QuotientRepaymentLimit
