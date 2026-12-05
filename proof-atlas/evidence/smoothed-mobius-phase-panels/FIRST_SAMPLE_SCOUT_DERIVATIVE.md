# First Sage sample. The actual 48th derivatives

The Scout build covers \(s=61/50+i\,12000701331193/4\) and its reflected parameter \(1-\overline s=-11/50+i\,12000701331193/4\). With \(a=691008+\tfrac12\), both integrands are the original slanted contour integrands, evaluated on the real mesh as \(g_s(x)=\operatorname{contourIntegrand}(s,a,x/128)\).

## Verified on Scout

For every \(x\in[-768,768]\), Lean proves for both \(s\)
\[
\|g_s^{(48)}(x)\|\le 10^{15}\,\frac{48!}{16^{48}}.
\]
The proof checks the integrand modulus on the whole complex disk of radius \(1/8\) in the contour coordinate. It uses the sine lower bound \(1/4\), the exponent derivative bound \(200\), and the real-center numerator bound \(64\). It identifies the principal and slanted logarithms on those disks, rescales to radius \(16\) in the mesh coordinate, then applies the Cauchy estimate. A separate derivative identity transfers the complex estimate to the actual real contour function at every order. [Disk proof](FirstSampleDisk.lean) · [48th-derivative proof](FirstSampleDerivative.lean)

This discharges the derivative hypothesis in the earlier quadrature remainder theorem. Each **scaled integral remainder**, before multiplication by \(1+i\), is strictly less than \(4.3\cdot10^{-18}\). Lean also specializes the exact Euler–Maclaurin identity to the 1,537-node grid. Both new modules passed target-module kernel replay on Scout under Lean 4.35.0 and the pinned Mathlib. All 14 audited declarations use only the three standard axioms. No RH or GRH assumption enters. [Replay receipt](FIRST_SAMPLE_SCOUT_DERIVATIVE.log)

## Endpoint follow-up

The [Scout endpoint replay](FIRST_SAMPLE_SCOUT_ENDPOINT.md) discharges the endpoint bound below and combines it with the other errors to certify the contour-to-grid step. The finite interval arithmetic remains open in Lean.

The exact grid theorem exposes the 24 Bernoulli endpoint terms as `endpointCorrection s`. The next analytic lemma for the existing Sage budget is
\[
\textstyle\frac1{128}\|\operatorname{endpointCorrection}(s)\|\le 2^{-73}
\]
for each of the two sample parameters. Each term uses \(g_s^{(2k-1)}(768)-g_s^{(2k-1)}(-768)\) for \(1\le k\le24\). The existing written estimate obtains the required smallness by using the stronger Gaussian decay on the two endpoint disks before applying Cauchy's estimate. The uniform \(10^{15}\) bound suffices for the integral remainder. The endpoint proof needs this sharper, localized modulus estimate. [Exact grid identity](FirstSampleDerivative.lean) · [Written endpoint estimate](FIRST_SAMPLE_SCOUT_CONTOUR.md)

After the endpoint lemma, Lean still needs the finite interval arithmetic for both node sums, \(\chi(s)\), and the two 691,008-term Riemann–Siegel sums. The separate Sage ball calculation already combines those values within \(5.35\cdot10^{-13}\) of the original Lean disk center. It remains external evidence for the finite arithmetic. The end-to-end `firstSampleBox` is open. [Sage replay](FIRST_SAMPLE_SCOUT_SAGE.log) · [Final disk implication in Lean](FirstSampleAnalytic.lean) · [Pinned original statement](https://github.com/hypatiaa/FVLT/blob/c28b992e586cd25f04008d87fa5eda3603ae2381/Lean/projects/smoothed-mobius-phase-panels/FirstPhasePanel.lean)
