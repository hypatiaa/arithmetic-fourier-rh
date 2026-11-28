# Which negative pairs pay the upper-half prime pairs?

Let \(B=\lfloor\sqrt t\rfloor\), and take both endpoints in the integer interval \((B/2,B]\). A positive ordered pair of distinct primes \((p,q)\) costs \(D(t/(pq))\), where \(D(x)=\zeta(2)x-\sum_{k\le x}\lfloor x/k\rfloor/k\). Assign its cost to row \(p\). In that row use the negative ordered pairs \((p,n)\) with \(n=2r,3r,5r\) and \(r\) prime, assigning \(n\) to its least prime factor and excluding prime squares. Their weights are divisible into fractions. This is a matching of weight, with no requirement that the negative endpoint divide the positive endpoint.

For an ordered pair \((a,b)=(gi,gj)\) write \(g=\gcd(a,b)\). Each payer above has \(g=1\) and reduced pair \((p,n)\). Indeed \(p\mid n\) would require \(n=p\) or \(n\ge2p>B\). The three sets of columns are disjoint. The ordered pair \((n,p)\) remains available in the complement. The certificate spends by least factor, then ascending \(n\), stopping partway through the final weight. Distinct prime rows use distinct ordered pairs.

## Both Sage windows

The bounds cover every integer cutoff in the indicated intervals. A row margin is the total capacity of the three classes minus the demand in one row. The column gives a lower bound valid for every prime row. The final two columns concern the entire signed divisor-pair remainder and its complement after setting aside the full three classes, respectively.

| Inclusive cutoffs | Prime rows | Minimum row margin, at least | Full \(R(t)\), at most | Complement less square, at least |
|---|---:|---:|---:|---:|
| 6,494,029–6,496,576 | 167 | 32.162493 | −648 | 2,263 |
| 246,928,484,461–246,928,492,560 | 19,383 | 3,038.681562 | −293,288 | 68,017,721 |
| 246,928,492,561–246,928,981,378 | 19,384 | 3,037.935012 | −293,263 | 67,991,355 |

The large window crosses \(496919^2\). In all three intervals every row spends all its \(2r\) and \(3r\) capacity and only part of its \(5r\) capacity. At \(t=6{,}494{,}029,\ p=1277\), the demand is 271.726121. The last payer is \((1277,1415)\) with \(1415=5\cdot283\); it pays 1.848956 out of 2.078407. Larger common multipliers are available elsewhere. For example \((2p,2n)\), with odd \(p\) prime and \(n=3r\) an odd squarefree semiprime, both reduced endpoints in \((B/4,B/2]\), gives a distinct negative family at \(g=2\). It spends zero in this matching.

Sage 10.9 encloses each row on an interval of constant \(B\) using separate endpoints for the linear term and the monotone floor sum in \(D\). The floor terms use exact integer quotient counts. Reciprocal sums use outward integer bounds, and \(\pi^2/6\) uses 128-bit Arb bounds. The script also directly sums the first row at each segment start in Arb. The bounds for full \(R\) use \(R=S_1-2A-\Delta\), previously computed enclosures of the whole signed row, the harmonic integral bounds for \(A\), and separate inner and upper-half bounds for the diagonal. These are independent checks on the matching; paying the prime demand alone gives no sign for full \(R\). Run **sage -python offset_windows.py** to reproduce the JSON. [Script](offset_windows.py) · [Per-class budgets and partial-payment examples](WINDOWS.json) · [Input signed-row enclosures](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/13ae40e98873b86b2bb97cb0532febc241be4867/proof-atlas/evidence/prime-first/SAGE.txt)

## Lean results at every cutoff

The formal payer set consists of all upper-half \(n\) with \(\mu(n)=+1\). For these pairs **payer_sign** certifies the negative sign and \(g=1\). With each weight between \(1/4\) and 7, the unconditional positive density of those \(n\), together with the Chebyshev bound for primes, gives **eventually_row_covered**. The theorem **eventual_payment** gives an actual fractional allocation bounded by each individual capacity. **eventually_unpaid_zero** and **unpaid_sqrt** prove that the unmatched prime demand eventually vanishes and that one constant bounds it by \(C\lfloor\sqrt t\rfloor\) at every cutoff, including zero. The proof gives no explicit threshold.

For the specific three classes, let \(d_p,c_p\) be row demand and capacity. Let \(T\) be the sum of all other signed off-diagonal pairs, and \(V=\sum_{a\le B}\mu(a)/a\). Lean's **three_bucket_balance** proves at every cutoff
\[
 R=(T-\zeta(2)tV^2)+\sum_p(d_p-c_p)_+-\sum_p(c_p-d_p)_+ .
\]
The theorem **full_absolute_bound** gives \(|R|\le Ct\exp(-a\sqrt{\log t})+L\lfloor\sqrt t\rfloor\) with unconditional constants \(a>0,\ C,L\ge0\). All eleven public theorems have kernel and axiom replays. Use Lean 4.35.0 with the predecessor modules available on LEAN_PATH, compile PrimeOffsets followed by PrimeOffsetsAudit, and run leanchecker. [Lean](PrimeOffsets.lean) · [Audit](PrimeOffsetsAudit.lean) · [Replay](LEAN_REPLAY.txt) · [Pinned prerequisite and replay instructions](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/6f2e308f01439e2cc2d861b2491a2f066337cf85/proof-atlas/evidence/divisor-pair)

## Why three classes suffice asymptotically

This additional deduction uses the unconditional prime number theorem on paper. Uniformly for \(1/2\le y\le1\) and fixed \(s\in\{1,2,3,5\}\),
\[
 \pi(By/s)-\pi(B/(2s))=\frac{B}{s\log B}(y-1/2)+o(B/\log B).
\]
Uniformity follows from the prime number theorem on a fixed compact range of positive multiples of \(B\). For large \(B\), all prime cofactors exceed 5, so the semiprime classes are disjoint. In row \(p\) integrate \(f(y)=D(t/(pBy))\) against each counting measure. The argument of \(D\) stays in \([1,5]\) for large \(B\). Thus the smooth part and the finitely many jumps have uniformly bounded total variation. Partial summation transfers the counting error uniformly in both \(t\) and the choice of \(p\). The common integral of \(f\) is bounded below by a positive constant: for \(x\ge1,\ m=\lfloor x\rfloor\), the tail \(x\sum_{m<k\le2m}k^{-2}\) alone is at least \(1/4\). Omitting \(q=p\) costs \(O(1)\). Dividing the weighted counts therefore gives
\[
 \frac{c_p}{d_p}\longrightarrow\frac12+\frac13+\frac15=\frac{31}{30}
\]
uniformly across the prime rows. The first two classes alone tend to \(5/6\). Unpaid prime demand with these particular payers is consequently zero eventually and bounded over all cutoffs. The specialization to these three classes via partial summation is separate from the Lean proof for the larger payer set. [Prime number theorem](https://arxiv.org/abs/cs/0509025)

## Why the unused negative weight must stay

Let \(P=\sum_p d_p\). There are order \(B/\log B\) upper-half primes, and weights at these endpoints are bounded above and below, so \(P=\Theta(B^2/\log^2 B)\). Uniform convergence of the ratios gives \(\sum_p(c_p-d_p)\sim P/30\). By the Lean absolute bound, \(R=o(t/\log^2 t)\). The exact identity above now gives
\[
 T-\zeta(2)tV^2=R+\sum_p(c_p-d_p)\sim P/30 .
\]
So the complement **after setting aside all three classes** is eventually positive of order \(t/\log^2 t\); it cannot by itself obey an upper square-root bound. The two finite windows already exhibit this effect. The remaining mathematical question is how accurately the unused negative credit offsets that complement. A pointwise one-sided square-root bound for their signed difference, the full \(R(t)\), remains open in this work.
