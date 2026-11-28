# Paying two more families from the same prime row

Let \(B=\lfloor\sqrt t\rfloor\), let \(p\) be prime in \((B/2,B]\), and let \(D(x)=\zeta(2)x-\sum_{k\le x}\lfloor x/k\rfloor/k\). In the signed off-diagonal sum, the ordered pair \((p,n)\) contributes \(\mu(p)\mu(n)D(t/(pn))\). Start with the previous allocation in row \(p\), which pays the distinct upper-half prime columns out of \(2r,3r,5r\) semiprime columns, in that order. [Original rule and signed balance](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/72322ac579d3ab9c6f31f62cedad68e76585c635/proof-atlas/evidence/prime-pair-offsets)

## The next positive pairs

Use the remaining credit in that same row to pay all upper-half endpoints \(n=35r\), then all \(n=210r\), where \(r\) is prime and coprime to the respective core. The core \(35=5\cdot7\) has two prime factors, and \(210=2\cdot3\cdot5\cdot7\) has four. Both endpoints therefore have Möbius sign \(-1\), so their ordered pairs with \(p\) contribute positively. An endpoint cannot have both forms, since that would require one prime cofactor to equal six times another.

All these ordered pairs already have reduced coordinates \((p,n)\) and common multiplier \(g=1\). No upper-half multiple of \(p\) except \(p\) itself lies in the box, and each \(n\) is composite. The payer \((p,5s)\) has sign \(-1\) when \(s\ne5\) is prime and 5 is the least prime factor. Resume at the unspent fraction of the previous final payer and exhaust those negative columns in ascending order. No row borrows another row's credit, and the reverse orientations remain in the complement. The construction is a fractional allocation of actual pair weight.

## Sage 10.9 certificate

All bounds apply to every cutoff in each inclusive span. The last two columns give lower bounds for the unused credit after both new families have been paid. The first is uniform across individual rows, and the second sums the rows. The JSON stores integer millionths of a weight.

| Cutoffs | Prime rows | \(35r\) columns | \(210r\) columns | Per row, at least | Total, at least |
|---|---:|---:|---:|---:|---:|
| 6,494,029–6,496,576 | 167 | 9 | 1 | 17.986522 | 5,248.157541 |
| 246,928,484,461–246,928,492,560 | 19,383 | 761 | 156 | 1,850.046771 | 42,223,712.862004 |
| 246,928,492,561–246,928,981,378 | 19,384 | 761 | 156 | 1,849.296026 | 42,196,030.449517 |

At the smaller start the new demand in row \(1277\) is 15.632150. The previous allocation left 0.229451 in column \(1415=5\cdot283\). After using that fraction and the intervening \(5s\) columns, the new allocation spends 0.440124 in column \(1765=5\cdot353\), leaving 1.799317 there. These displayed values are rounded; the JSON gives Arb enclosures. The certificate uses exact quotient counts, directed integer reciprocal bounds, and the previous interval row routine. It verifies sign, disjointness, and the worst individual row. Run **sage -python row_credits.py** with the original offset_windows.py in the sibling PRIME_PAIR_OFFSETS_20261128 directory. [Replay script](row_credits.py) · [Complete output](ROW_WINDOWS.json) · [Pinned prerequisite](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/72322ac579d3ab9c6f31f62cedad68e76585c635/proof-atlas/evidence/prime-pair-offsets/offset_windows.py)

## Unconditional second-order estimate on paper

Write \(L=\log B\), \(f(y)=D(t/(pBy))\), and \(I=\int_{1/2}^1 f(y)\,dy\). Throughout the prime rows, \(f\) and its total variation are bounded independently of \(p,t\), since the argument stays in \([1,5]\) for large \(B\). Also \(I\ge1/8\) by the elementary lower bound \(D(x)\ge1/4\) for \(x\ge1\). For fixed \(s\) and \(B\) sufficiently large all relevant prime cofactors exceed every prime factor of the core. Let \(W_s\) denote the weighted mass at endpoints \(sr\) with \(r\) prime. Omitting the diagonal from \(W_1\) costs \(O(1)\).

Apply partial summation to the unconditional prime number theorem with error \(O(x/\log^3 x)\), uniformly over the compact ranges \([B/(2s),B/s]\). The uniform bounded variation of \(f\) bounds the error in replacing the prime counting measure by \(dx/\log x\), including its jumps. Then
\[
 W_s=\frac B s\int_{1/2}^1 f(y)
 \left(\frac1L+\frac{\log s-\log y}{L^2}\right)dy+O(B/L^3).
\]
All errors are uniform in the prime row and in \(B^2\le t<(B+1)^2\). The cited quantitative PNT implies the stated log-power error without RH. [Fiori, Kadiri, and Swidinsky, *Sharper bounds for the error term in the prime number theorem*](https://arxiv.org/abs/2206.12557)

Form the residual
\[
 U_p=W_2+W_3+W_5-W_1-W_{35}-W_{210}.
\]
The reciprocal coefficients cancel because \(1/2+1/3+1/5-1=1/30=1/35+1/210\). This kills both the \(1/L\) term and the entire \(\log y/L^2\) term. The surviving coefficient is
\[
 K=\tfrac{\log2}{2}+\tfrac{\log3}{3}+\tfrac{\log5}{5}
     -\tfrac{\log35}{35}-\tfrac{\log210}{210}
 =\frac{104\log2+69\log3+35\log5-7\log7}{210}
 =0.90762147899\ldots>0 .
\]
Its sign also follows directly from \(7<2^3\). Thus \(U_p=KBI/L^2+O(B/L^3)\) uniformly. In particular every prime row eventually pays both added families. The old \(2r,3r\) columns alone have limiting capacity ratio \(5/6\), so the remaining credit is indeed on the \(5r\) columns. Summing over the order \(B/L\) prime rows gives aggregate unused credit \(\Theta(B^2/L^3)=\Theta(t/\log^3 t)\). This gains one power of \(\log t\) over the preceding allocation. The asymptotic proof here is on paper.

## What remains for the full signed remainder

Remove the old prime demand, all three original payer classes, and the two new positive families from the ordered off-diagonal sum. Write \(T'\) for the complement less \(\zeta(2)t(\sum_{a\le B}\mu(a)/a)^2\). Then \(R=T'-\sum_p U_p\) identically. The established unconditional absolute estimate for \(R\) implies \(R=o(t/\log^3 t)\), so \(T'\sim\sum_p U_p=\Theta(t/\log^3 t)\). The complement is still too large for a separate square-root upper bound. A proof for full \(R\) would have to control \(T'-\sum_p U_p\) at that scale. [Kernel-replayed absolute estimate](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/72322ac579d3ab9c6f31f62cedad68e76585c635/proof-atlas/evidence/prime-pair-offsets/PrimeOffsets.lean#L251)

More generally, a fixed finite list of distinct cores \(s\) with real charge coefficients \(a_s\) has logarithmic moments \(\sum_s (a_s/s)(\log s)^j\). Expanding the same integral to order \(j+1\) shows that the first nonzero moment controls its residual, with the positive integral \(I\) as a factor. For \(m\) distinct cores, vanishing of the first \(m\) moments forces \(a_s=0\) for each \(s\), by the Vandermonde determinant. Thus a fixed finite list with a nontrivial signed combination leaves a residual of some inverse-logarithmic order in this prime-row model. This does not decide cancellation against all other reduced-pair families.
