# Finite checks for two arithmetic readouts

## Full fair rosette

For the full CRT clock take one wheel of order \(q_p\) for each prime \(p\le X\), where \(q_p\) is its largest power at most \(X\). Character orthogonality on the whole clock gives \(\sum_{d\le X} M(\lfloor X/d\rfloor)^2\) as the mean energy. The Lean growth criterion linked from the atlas uses the specified *small-prime* support. The verifier for the full clock checks all \(X=1,\ldots,24\) using exact cyclotomic order-class traces. The actual target polynomial has zero vanishing ticks throughout this range.

For the allowed polynomial support at \(X=100\), the sharp **maximum fraction of distinct zero ticks** is **47/352**. The degree upper bound is **97/704**. The maximizing index \(88=2^3\cdot11\) uses three teeth of the 64-wheel and one tooth of the 11-wheel. Their union has fraction \(3/64+1/11-(3/64)(1/11)=47/352\). The maximum is over the allowed polynomials. The uniform length estimate for the loud arcs of the actual Möbius polynomial remains open. [Full-clock checker](fair_clock.py) · [Open arc estimate](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#rosette-open)

## Four labelled mod-5 frequencies

Take the same finite integer window and the same weights \(w_n=\mu(n)\), optionally restricted to \(\gcd(n,6)=1\), on both sides. Write \(U=(\mathbb Z/5)^\times\), \(K(s,b)=\sum_{a\in U}e^{2\pi i(sa+b/a)/5}\), \(R_b=\sum_{5\nmid n}w_n K(n^{-1},b)\) over the window, and \(M_\chi=\sum_n w_n\chi(n)\). For the Gauss sum \(\tau_\chi=\sum_{a\in U}\chi(a)e^{2\pi i a/5}\), the exact change of coordinates is
\[
R_b=\tfrac14\sum_\chi\overline{\chi(b)}\,\tau_\chi^2 M_\chi,\qquad
M_\chi=\tau_\chi^{-2}\sum_{b\in U}\chi(b)R_b.
\]
To obtain the second identity, sum \(\chi(b)K(n^{-1},b)\) over \(b\). Substituting \(b=av\), then \(a=nu\), supplies two Gauss sums and the factor \(\chi(n)\). Character orthogonality gives the first identity. Averaging opposite frequencies projects away the odd characters. A uniform bound for the four signed rows remains open.

The written calculation was checked in \(\mathbb Z[\zeta_{20}]\) with 16 inverse-transform identities, four Gauss-norm identities, and 536 forward prefix checks. This comparison carries no new Lean proof or kernel dependency. [Transform checker](mod5_sectors.py)
