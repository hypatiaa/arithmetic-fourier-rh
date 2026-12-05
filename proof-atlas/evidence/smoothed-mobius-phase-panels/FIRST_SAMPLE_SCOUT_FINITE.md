# First sample. Complex chi and certificates for the finite disk

The complex functional-equation factor now has a kernel-checkable enclosure. At the exact first sample \(s_0\), Lean proves
\[
\left|\chi(s_0)-(-3.015078690644852\cdot10^{-9}
                   +2.474844937327424\cdot10^{-9}i)\right|
       \le 3\cdot10^{-21}.
\]
The proof uses the cosine form of the functional equation to combine the exponential factors before evaluation. It applies the pinned order-one log-Gamma Stirling estimate, bounds the denominator perturbation and omitted remainder, and evaluates the stable model with binary-split certificates for logarithm, arctangent, exponential, and trigonometric functions. The recorded radius includes both the interval arithmetic and the analytic error. [Stable identity and error](FirstSampleChiStirling.lean) · [Complex disk](FirstSampleChiNumeric.lean)

The terms \(n=1,2\) were also certified for each of the actual off-line short sums. The proof uses the common phase \(e^{-it\log 2}\) and exact rational comparisons for the powers \(2^{-61/50}\) and \(2^{11/50}\). The two resulting prefix disks have radius \(10^{-13}\). [Prefix replay](FirstSamplePrefix.lean)

## The four input disks

The table records the four numerical inputs to this earlier assembly. Both stages that supply these inputs are now checked for this one point. [Final point certificate and replay](FIRST_SAMPLE_SCOUT_SHORTSUM.md)


The [full grid replay](FIRST_SAMPLE_SCOUT_GRIDS.md) has closed both contour-grid inputs below. The final assembly now takes only the direct and reflected full short-sum disks.

The four-input reduction uses disks of radius \(10^{-13}\):

| Lean input | Finite quantity | Rational center |
| --- | --- | --- |
| `firstDirectSumDisk` | Direct Riemann–Siegel sum, \(1\le n\le691008\) | \(0.5875442868327698+0.0983657933600666i\) |
| `firstReflectedSumDisk` | Reflected Riemann–Siegel sum, \(1\le n\le691008\) | \(6911.4771857970743943+569.5581463677182702i\) |
| `firstDirectGridDisk` | Direct 1,537-node grid | \(-0.000000022189571400723464-0.000000007334113232380817i\) |
| `firstReflectedGridDisk` | Reflected 1,537-node grid | \(-5.6885946686430066-1.8801983950206365i\) |

The original Scout finite replay checked the short-sum prefixes through \(n=2\). At this earlier replay stage, the full direct and reflected sums still needed certificates that control rounding across the entire range. The later grid replay has verified both contour-grid disks. The Sage balls supply independent numerical reference values. [Full short-sum balls](FIRST_SAMPLE_SCOUT_FINITE_SAGE.log) · [Grid balls](FIRST_SAMPLE_SCOUT_SAGE.log)

Lean verifies all rational centers and the norm arithmetic used to combine the four disks with the certified \(\chi(s_0)\) and Euler factor. The theorem `firstSampleBox_of_four_disks` goes directly from these certificates to the original box. The four modules passed Scout target-module kernel replay. All seven audited theorems use only Lean’s three standard axioms. The later theorem `firstSampleBox_of_shortSumDisks` supplies both grid premises. No RH or GRH assumptions enter. [Exact finite assembly](FirstSampleFiniteArithmetic.lean) · [Scout replay](FIRST_SAMPLE_SCOUT_FINITE.log)
