# First sample. Both contour-grid sum certificates

The exact direct and reflected contour grids each have 1,537 nodes at step \(1/128\). On Scout, Lean proves `firstDirectGridDisk` and `firstReflectedGridDisk`, each of radius \(10^{-13}\) about the rational center in `FirstSampleFiniteArithmetic.lean`. The two disks now supply both grid inputs of `firstSampleBox`. [Direct grid](FirstSampleDirectGrid.lean) · [Reflected grid](FirstSampleReflectedGrid.lean) · [Scout audit and kernel replay](FIRST_SAMPLE_SCOUT_GRIDS.log)

## How the certificates work

Lean rewrites the actual slanted integrands on the rational nodes. The arctangent and logarithm determine the argument and log modulus. The shared contour denominator reduces to a complex cosine because the crossing is the half-integer \(691008+\tfrac12\) and \(691008\) is even. For each inner node, the checker encloses the real exponential, sine, cosine, and reciprocal denominator with binary-split interval proofs. The addition tree accumulates the real and imaginary intervals separately. The supplied rational centers are targets for the checked inequalities. [Rational-node identity](FirstSampleGridFormula.lean) · [Certificate builder](FirstSampleGridBlocks.lean) · [Seed centers and generator](first-sample-grid-centers.json)

The two sets of **512 central nodes** are checked in four blocks each. For the outer nodes with \(2\le |w|\le6\), Lean sharpens the Gaussian phase estimate to at most \(-44\), which bounds each omitted integrand by \(10^{-17}\). This controls all outer rows together without needing individual interval evaluations. It then restores the trapezoidal half weights at the endpoints and scales the sum by \((1+i)/128\). The resulting theorem controls the original exact finite grid. [Outer phase and sum bound](FirstSampleGridOuter.lean) · [Grid assembly](FirstSampleGridAssembly.lean)

## From the grids to the short sums

The theorem below is the two-input reduction at the grid stage. The subsequent Scout replay verifies both full short-sum inputs. [Final point certificate and replay](FIRST_SAMPLE_SCOUT_SHORTSUM.md)


`firstSampleBox_of_shortSumDisks` requires only the direct and reflected 691,008-term Riemann–Siegel sums. The complex \(\chi(s_0)\), both contour grid disks, the analytic quadrature error, and the final error propagation are proved in Lean. The full paired short-sum certificate was built separately in compact, resumable blocks. No RH or GRH hypothesis enters the grid or final conditional theorems. [Two-input theorem](FirstSampleTwoGridDisks.lean)
