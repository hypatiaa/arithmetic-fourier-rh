# Lean bridge for the phase-aware panels

[SmoothedMobiusPhasePanels.lean](SmoothedMobiusPhasePanels.lean) formalizes the analytic certificate that sits between the Taylor coefficients and the bound for the principal-character reciprocal. It uses the Nucleus v36 toolchain, Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. [Axiom audit source](PhasePanelsAxiomAudit.lean)

The target-module kernel replay passed against the pinned imports. All 15 public theorems use only the standard axioms propext, Classical.choice, and Quot.sound. The SHA-256 in the receipt matches the saved Lean source. [Nucleus replay and axiom output](PHASE_PANELS_NUCLEUS_REPLAY.log)

## What the module proves

- **circle_average_filter** proves the exact finite root-of-unity average for a rotating mode.
- **norm_series_sub_folded_le** proves that the Taylor series and its polynomial with folded coefficients differ by at most
  \[
  \frac{M q^m}{1-q}\left(1+\frac1{1-q^m}\right)
  \]
  when the scaled coefficients satisfy \(\|a_n\|\le Mq^n\), \(0\le q<1\), and the normalized argument has modulus at most one. The proof bounds the missing tail and the coefficients aliased into the retained modes.
- **principalThree_reciprocal_of_folded_series** combines that error bound with the signed complex projection to prove \(\zeta(s)\ne0\) and \(\bigl|1/((1-3^{-s})\zeta(s))\bigr|\le1/\mathrm{floor}\). The hypotheses explicitly include the Taylor representation, coefficient envelope, and phase inequality.

This module has no RH or GRH hypothesis. The actual Taylor sample enclosures, the rectangle coverage, the Hardy sign bracket, and the assembled Mellin cutoff remain in the separate Sage certificate. An end-to-end Lean proof of the numerical rectangle still needs verified inputs to the panel theorem. The uniform cancellation estimate remains open. [Sage rectangle and finite cutoff](index.html#sage) · [Exact panel data](smoothed-phase-aware-sage.json)

## The two poles in centered coordinates

Write \(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)\) away from its poles, and use the centered coordinate \(u=2s-1\). Lean proves the reflection of \(\Lambda((u+1)/2)\) under \(u\mapsto-u\). It also proves the exact principal parts

\[
\Lambda((u+1)/2)=G(u)+\frac{2}{u-1}-\frac{2}{u+1},
\]

with \(G\) entire, and proves the two punctured limits separately. The residues in the \(u\)-coordinate are \(+2\) at \(u=1\) and \(-2\) at \(u=-1\). These are the completed function’s poles at \(s=1\) and \(s=0\), expressed in the centered coordinate.
