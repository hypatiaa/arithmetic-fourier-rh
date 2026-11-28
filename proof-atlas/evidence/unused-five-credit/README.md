# Spending the remaining 5r credit

The unused weight in each upper-half prime row pays the positive columns \(35r\) and \(210r\) at every cutoff in both Sage windows. The uniform per-row credit left over is at least 17.986522 in the smaller window and 1,849.296026 in the larger. All cofactors \(r\) are prime and coprime to their core. [Whole-window certificates](ROW_WINDOWS.json) · [Matching rule, worked example, and derivation](ROW_MATCHING.md)

## What Lean proves without RH

- **disjoint_cores** and **selected_pair** prove the two families are disjoint. Every selected ordered pair is positive, has common multiplier one, and lies outside the original charged pairs.
- **full_balance** and **unpaid_less_unused** identify the exact contribution to full \(R(t)\) at every natural cutoff. If \(T'\) is the complementary pair sum less the square and \(U_p\) is the signed row credit remaining after both purchases, then \(R(t)=T'-\sum_p U_p\). The identity also holds when a row has a shortfall.
- **first_coefficient** proves cancellation of the leading reciprocal coefficient. **second_coefficient_pos** proves that the next logarithmic coefficient is strictly positive. The weighted prime-number-theorem expansion converting those coefficients into an asymptotic remains a paper argument. It gives \(\sum_p U_p=\Theta(t/\log^3 t)\), a gain of one logarithm over the preceding matching.
- **full_upper_iff_signed_row** proves that a pointwise upper bound \(R(t)\le C\lfloor\sqrt t\rfloor\), for some uniform constant, is equivalent to the corresponding bound for the harmonic Möbius row \(S_1(t)\). Each direction uses the already proved square-root bounds on \(A\) and the diagonal. The available unconditional bound for the whole remainder is still \(|R(t)|\le C_1t\exp(-a\sqrt{\log t})+C_2\lfloor\sqrt t\rfloor\). The missing estimate controls the difference between the unused credit and the complementary sum at square-root scale.

[Lean source](FiveCredit.lean) · [Axiom audit](FiveCreditAudit.lean) · [Kernel replay](LEAN_REPLAY.txt) · [Prior unconditional bound for the full remainder](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/72322ac579d3ab9c6f31f62cedad68e76585c635/proof-atlas/evidence/prime-pair-offsets/PrimeOffsets.lean#L251)

## Replay

Compile **FiveCredit.lean**, then **FiveCreditAudit.lean**, using Lean 4.35.0 with the compiled **PrimeOffsets** package and its imports on LEAN_PATH. The replay used warnings as errors and ran leanchecker on each module. Run **sage -python row_credits.py** with this evidence directory next to the original **prime-pair-offsets** directory. The script emits the values recorded in ROW_WINDOWS.json as integer millionths, except for the direct Arb examples. [Pinned predecessor](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/72322ac579d3ab9c6f31f62cedad68e76585c635/proof-atlas/evidence/prime-pair-offsets) · [Sage script](row_credits.py)
