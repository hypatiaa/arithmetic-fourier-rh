# First Sage sample. Functional-equation factor and the remaining finite disk

Lean proves \(\lvert\chi(s_0)\rvert\le1\) at \(s_0=61/50+i\,12000701331193/4\), so the requested \(250{,}000\) bound follows. The argument does not evaluate any Gamma values numerically. The Gamma recurrence and conjugation turn the absolute Gamma ratio into
\[
\frac{|\Gamma(0.89+i\,\Im s_0/2)|}
     {|\Gamma(0.61+i\,\Im s_0/2)|\,|(1-s_0)/2|}.
\]
On this short horizontal segment the digamma bound gives a derivative of \(\log|\Gamma|\) of magnitude at most \(48\). Since the segment has length \(0.28\), the positive-real-part Gamma ratio is at most \(3^{14}\). The \(\pi\)-power contributes at most \(4\), and \(|(1-s_0)/2|\ge10^{12}\). Lean checks the resulting inequality. [Chi proof](FirstSampleChi.lean) · [Pinned Gamma factor source](https://github.com/smmercuri/zeta/blob/af5c233dc3916fb515e39cd8c3902b1c7615c2bf/Zeta/Analysis/SpecialFunctions/GammaFactor.lean) · [Pinned digamma estimate](https://github.com/smmercuri/zeta/blob/af5c233dc3916fb515e39cd8c3902b1c7615c2bf/Zeta/Gamma/TrigammaDecay.lean)

Let \(Q(s)\) be the exact 1,537-node contour grid and set \(G=-Q(s_0)-\chi(s_0)\overline{Q(1-\overline{s_0})}\). The two contour errors are each below \(8\cdot10^{-18}\). Applying the proved multiplier bound \(1\) and the Euler-factor norm bound \(2\) gives
\[
\left|(1-3^{-s_0})\big(\operatorname{rsTail}(s_0,691008)-G\big)\right|
   \le 3.2\cdot10^{-17}.
\]
This closes the original \(5\cdot10^{-12}\) weighted contour budget. The Lean bridge identifies the Scout sample and its reflection with those in the original `firstSampleBox` statement. [Exact grid correction](FirstSampleChi.lean) · [Weighted budget and final reduction](FirstSampleGridReduction.lean) · [Scout replay and hashes](FIRST_SAMPLE_SCOUT_CHI.log)

## Remaining finite enclosure

The [finite arithmetic follow-up](FIRST_SAMPLE_SCOUT_FINITE.md) now certifies the complex value of \(\chi(s_0)\), checks the first two short-sum terms, and reduces the finite disk to four explicit sum certificates.

The integrated theorem `firstSampleBox_of_finiteDisk` has one input, `firstSampleFiniteDisk`:
\[
\left|(1-3^{-s_0})\big(\operatorname{rsMain}(s_0,691008)+G\big)
     -(0.737050216880+0.054136478228\,i)\right|
       \le 5\cdot10^{-12}.
\]
The finite arithmetic certificate must enclose the two 691,008-term power sums, the two contour grid sums, and the complex value of \(\chi(s_0)\) used in their combination. The modulus bound just proved is sufficient for the error propagation, while the finite expression uses the phase of \(\chi(s_0)\) as well. Scout's Sage calculation already has an outward enclosure whose distance to the displayed center is below \(5.35\cdot10^{-13}\), even after quadrature allowance. The remaining step is a Lean proof of the finite disk. No RH or GRH hypothesis enters the reduction. [Sage replay](FIRST_SAMPLE_SCOUT_SAGE.log) · [Finite disk definition](FirstSampleGridReduction.lean) · [Original public sample statement](https://github.com/hypatiaa/FVLT/blob/c28b992e586cd25f04008d87fa5eda3603ae2381/Lean/projects/smoothed-mobius-phase-panels/FirstPhasePanel.lean)
