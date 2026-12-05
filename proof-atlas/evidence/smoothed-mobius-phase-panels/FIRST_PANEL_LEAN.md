# First phase panel in Lean

The first panel covers \(0.9\le \Re s\le1\) and \(H-2\le \Im s\le H-3/2\), with \(H=3{,}000{,}175{,}332{,}800\). The Sage enclosure uses the principal-character function \(L(s)=(1-3^{-s})\zeta(s)\). The [Lean module](FirstPhasePanel.lean) compiles and its target-module kernel replay passes on Nucleus with Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. All seven public theorems use only propext, Classical.choice, and Quot.sound. No RH or GRH assumption enters. [Replay and axiom audit](FIRST_PANEL_NUCLEUS_REPLAY.log)

## Checked panel arithmetic

The replay uses the actual Sage boxes rounded outward to ten decimal places. Lean proves the corner bound \(\left|(s-c)/(27/100)\right|\le19/20\) throughout the panel for \(c=19/20+i(H-7/4)\). It checks 35 integer sum-of-squares inequalities for the weighted nonconstant coefficients and the exact sum of their modulus caps. From the constant coefficient box it proves a modulus lower bound of \(0.7255\).

The cap for the nonconstant sum is \(0.137441\). With \(M=5\cdot10^{10}\) and \(q=3/8\), the geometric Taylor and alias error is at most \(0.0001\). These imply \(|L(s)|\ge0.5879\) on the panel **given the Taylor representation, coefficient envelope, and boxes**. The conditional reciprocal bound is \(10000/5879\). The Sage projection certificate used a different enclosure and reported \(|L(s)|>0.5788765\). Both are finite bounds for the same panel. [Exact exported coefficient and sample boxes](first-phase-panel-boxes.json) · [Sage exporter](export-first-phase-panel-sage.py)

## The first sample input

The original panel module states the point-evaluation obligation below. The subsequent Scout replay proves this one point; the other point enclosures and the coefficient transfer remain open. [Final point certificate and replay](FIRST_SAMPLE_SCOUT_SHORTSUM.md)


**firstSampleBox** is the first missing evaluation lemma at index zero. Lean identifies the point exactly as \(s_0=61/50+i(H-7/4)\). The obligation is

\[
0.7370502168\le \Re L(s_0)\le0.7370502169,\qquad
0.0541364782\le\Im L(s_0)\le0.0541364783 .
\]

Sage obtains these intervals from complex ball evaluation at the actual point. The Lean module states them as a proposition and delegates its proof to the subsequent first-sample replay. An end-to-end panel proof still needs the other sample bounds, the certified DFT step that feeds all sample values into the coefficient boxes, and the analytic coefficient envelope. The mathematical statement at the panel depends on these inputs. The uniform cancellation problem remains open. [First sample and the final panel theorem](FirstPhasePanel.lean) · [Baseline root-of-unity and Taylor bridge](SmoothedMobiusPhasePanels.lean) · [FLINT high-height evaluation](https://flintlib.org/doc/acb_dirichlet/index.html#the-riemann-siegel-formula)
