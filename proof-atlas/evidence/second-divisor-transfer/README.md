# Applying the proper-divisor transfer twice

Write \(B=\lfloor\sqrt t\rfloor\). After the second transfer, the full ordered quadratic form uses only coordinates \(1\le a,b\le\lfloor B/4\rfloor\). For \(B\ge4\), Lean proves the exact identity
\[
R(t)=-C_1(t)-S_2(t)-\Delta(t).
\]
Here \(C_1\) is the first pair of completed squares, \(S_2\) is the twice-reduced signed form after that expense, and \(\Delta\) is the original diagonal. Restoring the squares gives \(Q=C_1+S_2\). Thus \(R(t)\le y\) holds precisely when \(S_2(t)\ge-y-C_1(t)-\Delta(t)\). [Second transfer and threshold](SecondTransfer.lean#L42)

## An unconditional payment for the negative diagonal

Let \(H\) be the first reduced kernel. Among its indices \(B/4<a\le B/2\), the cost of paying each negative diagonal coefficient is \(N_2=\sum_a\mu(a)^2\max(0,-H(a,a))\). Lean bounds that cost by \(4K(8)B\) for every natural cutoff, with \(K(q)=\sum_{j\le q}\lfloor q/j\rfloor/j\). A squarefree counting argument using the actual mask \(\mu(a)^2\) proves the stronger \(\Delta-N_2>3B/10\) for **every** \(B\ge10^{14}\). The partition inequalities and rational totals are proved on paper and checked in Sage. Lean checks the signed bin summation and the implication from the explicit bin estimate to the stated margin. [All-cutoff Lean bound](DiagonalAllowance.lean#L48) · [Uniform proof](DIAGONAL_COVER.md) · [Bin certificate](DIAGONAL_BINS.json)

## Both original windows

Sage computed the signed contribution on the entire second outer square \((B/4,B/2]^2\), including both orders of each off-diagonal pair. Its value is negative throughout both windows. Adding \(C_1\) leaves a positive balance throughout. The last column uses an independent enclosure of the full remainder via \(R=S_1-2A-\Delta\).

| Window or segment (inclusive) | Minimum of \(C_1\) plus second outer square | Upper bound on full \(R(t)\) |
|---|---:|---:|
| 6,494,029–6,496,576 | 119719/2145 | −2,367 |
| 246,928,484,461–246,928,492,560 | 560392453/90090 | −681,398 |
| 246,928,492,561–246,928,981,378 | 156388387/25740 | −681,077 |

Paying each negative diagonal entry separately leaves at least **1,475** in the smaller window and **339,957** in the larger. These certified margins use the actual squarefree indices and hold at every cutoff. [Exact diagonal expenses](FINITE_DIAGONAL_COVER.json) · [Integer replay](finite_diagonal_cover.py)

The large window crosses a square. The two original windows contain 2,548 and 496,918 cutoffs respectively. The underlying second-outer traces also cover the three full square shells. [Signed window traces](SECOND_WINDOWS.json) · [Full diagonal and remainder enclosures](FULL_DIAGONAL.json)

## Where the off-diagonal estimate meets the Mertens problem

At \(B=4x,\ t=16x^2\), consider **every** pair with \(39x/40<a,b\le x\) in the restored form. The duplicate \(4a\) cancels in the iterated transfer. The remaining one-coordinate expression is \(f(a)-f(2a)-f(3a)\). Every coefficient on this square is \(h=-567299/720720\), so the actual signed contribution is exactly
\[
h\,[M(x)-M(\lfloor39x/40\rfloor)]^2 .
\]
For any exponent \(u>0\), an \(O(x^u)\) bound for this fixed-ratio increment is equivalent to the same bound for \(M(x)\), by summing over successive contractions by \(39/40\). Thus bounding the magnitude of this isolated block by \(O_\epsilon(B^{1+2\epsilon})\) for all \(\epsilon>0\) would imply RH. This is a square block including its diagonal. Its individual diagonal terms have total magnitude at most \(|h|x\). The obstruction at the requested power scale survives removal of that diagonal. [Fibre coefficient](PrimeFibre.lean#L83) · [Exact Möbius square](MobiusStrip.lean#L23) · [Equivalence](MobiusStrip.lean#L97)

In the large window there are 327 prime fibres on the constant-coefficient region. Their restricted \(-Q-\Delta_{\rm fibres}\) exceeds 82,344 throughout, while the full \(R\) is negative. This records cancellation with other terms. **The uniform full upper bound remains open.** The all-\(\epsilon\) family of signed budget estimates is itself equivalent to RH. Any route that seeks a weaker intermediate lemma must keep the interaction of the fixed-ratio block with its complement. [Prime-fibre certificates](PRIME_FIBRES.json) · [Full budget equivalence](SecondTransfer.lean#L83)

## Reproduction

The four theorem modules and the audit used Lean 4.35.0 and mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. With the prerequisite modules and their imports on LEAN_PATH, compile SecondTransfer, PrimeFibre, MobiusStrip, DiagonalAllowance, and SecondAudit, in that order. The audit lists the axioms for all 19 public theorems. [Capacity prerequisite](../mobius-band-payment/Capacity.lean) · [Downstream prerequisite](../hard-pair-bridge/Downstream.lean) · [Kernel replay](LEAN_REPLAY.txt)

Run each script with Sage 10.9 from this directory. Each prints its JSON certificate.

```sh
sage -python reduced_windows.py
sage -python full_diagonal.py
sage -python prime_fibres.py
sage -python diagonal_bins.py
sage -python finite_diagonal_cover.py
```
