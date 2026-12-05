# First Sage sample. Endpoint terms on Scout

Lean proves for both actual contour integrands that the sum of the 24 Bernoulli endpoint terms satisfies
\[
\frac1{128}\|\operatorname{endpointCorrection}(s)\|\le 2^{-73}.
\]
Here \(s\) is either \(61/50+i\,12000701331193/4\) or its reflected parameter \(-11/50+i\,12000701331193/4\). [Endpoint theorem](FirstSampleEndpoint.lean)

At either endpoint, the checked real phase is at most \(-96\). Moving across its complex disk costs at most \(25\) in the exponent. The power amplitude is at most \(32\), and the reciprocal sine denominator contributes at most \(2\). Lean bounds the resulting disk modulus \(64e^{-71}\) by \(M=2^{-71}\) using \(e\ge5/2\). The same Cauchy argument as in the derivative replay gives \(M\,j!/16^j\) for every mesh derivative of order \(j\) at either endpoint. [Endpoint disk bound](FirstSampleDisk.lean) · [Cauchy transfer](FirstSampleDerivative.lean)

For \(k=1,\ldots,24\), put \(j=2k-1\). The Bernoulli coefficient is bounded by \(4/6^{2k}\) and the difference of the two derivatives by \(2M\,j!/16^j\). Since \(j!\le96^j\), each term has norm at most \(8M/6\). Summing the 24 bounds and dividing by \(128\) gives \(M/4=2^{-73}\).

## Complete contour-to-grid error

The same Lean module combines the endpoint bound with truncation and the scaled integral remainder. For each contour, the error from replacing the infinite integral by the exact 1,537-node trapezoidal sum is strictly below \(8\cdot10^{-18}\), including the speed \(1+i\). The combination with a complex multiplier \(m\) on the conjugate reflected contour has error below \(8\cdot10^{-18}(1+|m|)\). The three target modules passed kernel replay on Scout. All 11 audited declarations use only Lean's three standard axioms. No RH or GRH hypothesis enters. [Combined error theorem](FirstSampleEndpoint.lean) · [Scout replay and hashes](FIRST_SAMPLE_SCOUT_ENDPOINT.log)

## What firstSampleBox still needs

The [functional-equation follow-up](FIRST_SAMPLE_SCOUT_CHI.md) proves \(|\chi(s_0)|\le1\) and closes the weighted tail budget described below. The exact finite disk is the remaining input.

Use the exact two trapezoidal sums in the correction, with \(m=\chi(s_0)\). For the weighted tail budget in `firstSampleBox_of_rs_enclosures`, the existing Euler-factor bound \(2\) and even the loose bound \(|\chi(s_0)|\le250000\) would suffice: \(2\cdot8\cdot10^{-18}(1+250000)<5\cdot10^{-12}\). Sage encloses \(|\chi(s_0)|\) near \(3.9007124\cdot10^{-9}\). Lean still needs a certificate for this factor.

For the other input, Lean must show the complete finite expression is within \(5\cdot10^{-12}\) of `boxCenter`. This is the expression with the two 1,537-node contour sums and the two 691,008-term Riemann–Siegel sums, multiplied and combined with the functional-equation and Euler factors. The Sage values and rigorous ball arithmetic for these sums are already recorded. The Lean proof of the discretization error applies to the exact finite sums, whose numerical enclosures are still external to Lean. [Exact final Lean inputs](FirstSampleAnalytic.lean) · [Scout Sage balls](FIRST_SAMPLE_SCOUT_SAGE.log)
