# Signed prime-count errors across Möbius cofactors

The scan with rounding enclosures covers every integer cutoff from 2 through \(10^8\). On the excursion containing \(V(X)=-2739\), the short and long cofactor sums usually reinforced. The short group showed substantial cancellation among its own signed rows. The scan gives a finite bound and an exact arithmetic target for a uniform proof. It uses no RH or GRH input.

[Scan source](signed-cofactors.mjs) · [All-cutoff summary and independently recomputed checkpoints](signed-cofactors-results.json)

## Two exact centerings

Let \(a(n)=\mu(n)1_{(n,6)=1}\), let \(C_6(y)=\#\{1\le n\le y:(n,6)=1\}\), and write \(\psi_6(y)=\sum_{n\le y,(n,6)=1}\Lambda(n)\). Define the logarithm-weighted band \(W(X)=\sum_{X/2<n\le X}a(n)\log n\) and \(H(X)=\sum_{d\le X}a(d)/d\). For the ordinary error \(E(y)=\psi_6(y)-y\), the exact cofactor sum is

\[
J(X)=\sum_{d\le X}a(d)[E(X/d)-E(X/(2d))]
    =-W(X)-\tfrac12 X H(X).
\]

There is also an exact centering that eliminates the harmonic term. For \(E_*(y)=\psi_6(y)-3C_6(y)\),

\[
J_*(X)=\sum_{d\le X}a(d)[E_*(X/d)-E_*(X/(2d))]=-W(X)\qquad(X\ge2).
\]

The first formula uses \(a*(\Lambda 1_{(\cdot,6)=1})=-a\log\). The second uses \(a*1_{(\cdot,6)=1}=1_{n=1}\), whose band contribution vanishes at \(X\ge2\). The factor 3 matches the coprime-to-six density. Each individual error changes by \(O(1)\) under this replacement. Their signed total changes by exactly \(XH(X)/2\).

At \(D=\lfloor\sqrt X\rfloor\), sum the \(d\le D\) terms directly. Switching order in the \(d>D\) part of \(J_*(X)\) gives the exact dual formula

\[
\sum_{\substack{k\le D\\(k,6)=1}}(\Lambda(k)-3)
\big[S_6(X/k)-S_6(\max(D,X/(2k)))\big],
\qquad S_6(y)=\sum_{d\le y}a(d).
\]

The upper limit follows from \(X<(D+1)^2\). The \(k=1\) term alone is \(-3V(X)\) once \(D\le X/2\). The switched sum still depends on sharp signed prefixes. Absolute weights on these prefixes alone do not give a contraction on the square-root scale: \(\sum_{k\le D,(k,6)=1}|\Lambda(k)-3|/\sqrt k\) grows at least as a constant times \(\sqrt D\), already on multiples of 35 coprime to six, where the weight is 3.

## All-cutoff test

This table gives the ordinary error \(\psi_6-y\) in the original question. Entries are approximations to the signed log-weighted sums. At each shown point, the enclosure radii for the ordinary short, long, and total sums are all below 351. The exact \(V\) column uses integer Möbius signs. The receipt has the individual radii and the results for both centerings.

| \(X\) | \(V(X)\) | Short \(d\le\sqrt X\) | Long \(d>\sqrt X\) | Total \(J(X)\) |
|---:|---:|---:|---:|---:|
| 10,000,000 | 708 | −7,336.96 | −4,079.77 | −11,416.73 |
| 68,226,537 | 0 | −437.39 | +1,090.94 | +653.56 |
| 73,791,943 | −2,739 | +27,746.97 | +21,386.39 | +49,133.36 |
| 77,774,198 | 0 | +21.91 | +86.25 | +108.16 |
| 100,000,000 | 726 | −9,363.84 | −3,899.91 | −13,263.75 |

On the 9,547,662 excursion cutoffs, both parts are certified to have the same nonzero sign at **9,537,759** cutoffs and opposite signs at **157**. The conservative error margins leave the other 9,746 sign tests undecided. The comb-centered calculation shows the same effect with 9,537,378 certified reinforcements. At the −2,739 peak, summing the short comb-centered rows with absolute values costs about 123,722, against a signed short sum of about 27,696. There is substantial cancellation inside the short rows while the two groups reinforce each other.

| Integer range | Upper bound on \(|J(X)|/(\sqrt X\log X)\) | Upper bound for \(J_*\) in the same units |
|---|---:|---:|
| \(10^3\)–\(9,999\) | 0.584 | 0.610 |
| \(10^4\)–\(99,999\) | 0.432 | 0.429 |
| \(10^5\)–\(999,999\) | 0.393 | 0.389 |
| \(10^6\)–\(9,999,999\) | 0.324 | 0.318 |
| \(10^7\)–\(10^8\) | 0.347 | 0.341 |
| Entire −2,739 excursion | 0.318 | 0.314 |

Rounded upper bounds in this table include the stated approximation errors. To reproduce, run `node signed-cofactors.mjs 100000000`. For the short sum each pair \((d,k)\) contributes on the integer interval \([\max(dk,d^2),2dk)\). A segmented scan accumulates its entry and exit. Separate quotient queries compute both parts at the checkpoints. The total also follows from a separate segmented Möbius factorization and the exact convolution with rounded prime-log weights. With a constant weight assigned to all powers of a given prime, the coefficient identity still holds, with \(\log n\) replaced by the sum of the rounded prime weights on squarefree \(n\).

For arithmetic enclosures, the computation rounds logs to integer multiples of \(2^{-19}\). Before rounding it evaluates \(\log p\) after removing a binary power, using 16 positive terms of \(2\operatorname{atanh}z\) with \(0\le z\le1/3\). The series remainder is bounded by \(2(1/3)^{33}/(33(1-1/9))\). The binary64 rounding error in the positive series and binary-power recombination is below \(10^{-10}\) on this domain, so each fixed-point log differs from the real log by less than \(2^{-19}\). Each prime-log term contributes at most once to each ordered factorization. There are no more than \(\lfloor\log_5(10^8)\rfloor=11\) prime-power divisors per eligible integer. Bounding all signed weights by 1 gives the error for each partition and for their total. The harmonic prefix uses rounded reciprocals in units of \(2^{-50}\) with a per-term error below one unit. The budget comparison uses the floor square root and a downward log bound. The integer additions use binary64 in its exact integer range. A total absolute-work bound for the log-and-comb events is below \(2^{53}\) even if both endpoints are charged. The receipt includes a separate rounding margin for the final ordinary-centering arithmetic.

## The uniform target

The original **ordinary centered sum alone** is a sufficient target. With

\[
F(s)=\sum_{n\ge1}a(n)n^{-s}=\frac{1}{\zeta(s)(1-2^{-s})(1-3^{-s})},
\]

the Mellin integral of \(J(X)\) over \([1,\infty)\) with measure \(X^{-s-1}dX\) is, for \(\operatorname{Re}s>1\),

\[
\frac{1-2^{-s}}{s}F'(s)-\frac{F(s)}{2(s-1)}.
\]

To see this, a band term at \(n\) contributes on \([n,2n)\), and a harmonic-prefix term at \(d\) contributes on \([d,\infty)\). An integer-cutoff bound extends to real cutoffs because on \([n,n+1)\), both \(W\) and \(H\) are constant and \(J\) changes by at most \(\tfrac12(1+\log n)\). A uniform bound \(|J(X)|\ll_\epsilon X^{1/2+\epsilon}\) for every \(\epsilon>0\) would make the Mellin expression holomorphic in \(\operatorname{Re}s>1/2\). At a zero \(\rho\) of \(\zeta\) in that half-plane, \(\rho\ne1\), the \(F'\) pole has one higher order than the \(F\) pole and its coefficient is nonzero. The poles cannot cancel. This excludes such a zero. The same power-scale bound for \(J_*\) is equivalent to the original band bound by dyadic summation and partial summation. In the other direction the band bound also controls \(H(X)\) by dyadic summation and partial summation. The Euler product’s limit as \(s\downarrow1\) gives zero for the full series \(\sum a(n)/n\).

Thus neither centering hides a further main-term estimate that could pay for a large residual. The scan rules out relying on cancellation of these two cofactor groups. The missing direct estimate is a uniform square-root-scale bound **within the signed prime-error convolution**. The principal-window theorem gives such a bound by a separate, already verified route. [Principal-window proof and audit](https://github.com/hypatiaa/FVLT/blob/deb26a3905cb970c061850d12080239f3b73f903/Lean/projects/square-root-cancellation/principal-window/README.md)
