# The original diagonal pays every negative second-outer diagonal entry

Let \(B=\lfloor\sqrt t\rfloor\), \(D=\lfloor B/2\rfloor+1\), and \(A=(B/4,B/2]\cap\mathbb N\). Write \(H(a,b)\) for the first reduced kernel acting on the inner coordinates and
\[
 N_2(t)=\sum_{a\in A}\mu(a)^2\,\max(0,-H(a,a)).
\]
The elementary estimate and rational certificate below prove, for every \(t\) with \(B\ge10^{14}\),
\[
 \boxed{\displaystyle \Delta(t)-N_2(t)>\frac3{10}B.}
\]
This pays each negative second-outer diagonal entry in full using the original \(\Delta\). Any use of the same weight to pay other families must subtract this expense first. The off-diagonal entries and mixed terms remain. This result is a written proof with an exact Sage computation. [Bin program](diagonal_bins.py) · [Rational certificate](DIAGONAL_BINS.json)

## Pointwise bounds in normalized coordinates

Write \(x=a/B,\ z=t/B^2\) and \(K(q)=\sum_{d=1}^{q}\lfloor q/d\rfloor/d\). For \(B\ge10^6\) the entire shell has \(1\le z\le z_*=1+3/10^6\). The summand of \(\Delta\) before multiplication by \(\mu(a)^2\) is
\[
 \zeta(2)z/x^2-K(\lfloor z/x^2\rfloor)\ge 1/4.
\]
For \(y=z/x^2\ge1,\ m=\lfloor y\rfloor\), the discarded tail \(y\sum_{m<j\le2m}j^{-2}\) alone proves \(1/4\). Also \(\zeta(2)>411/250\) by its first 100 terms and the lower tail \(1/101\).

Divide \((0,1]\) into 1,024 equal half-open bins \((l,r]\). In every bin take the diagonal lower bound \(1/4\). Where \(l\ge1/8\) improve it by taking the maximum with
\[
 (411/250)/r^2-K(\lfloor z_*/l^2\rfloor).
\]
All kernel arguments here are at most 64.

For \(a\in A\), the multiples in the first outer half are \(2a\) and, if \(h=[3a\le B]=1\), \(3a\). Let \(k_j=K(\lfloor z/(jx^2)\rfloor)\). The count of these multiples lying below the first completion's cutoff \(L=\lfloor t/(3D)\rfloor\) is \(s=[6Da\le t]\). Indeed \(9Da/B^2>9/8>z_*\), so \(3a\) cannot be below that cutoff. The exact reduced diagonal is therefore
\[
 H(a,a)=k_1-2k_2-2h k_3+k_4+2h k_6+h k_9
       -\tfrac52(1+h)^2-\tfrac43s .
\]
This expansion includes both mixed orientations. In each bin in \((1/4,1/2]\), the certificate enumerates all possible \(h\), and uses \(s\le[3l\le z_*]\). For each term with positive coefficient use the kernel at \(\lfloor 1/(jr^2)\rfloor\) as a lower bound. For each negative coefficient use the kernel at \(\lfloor z_*/(jl^2)\rfloor\) as an upper bound. The positive part of the negated result bounds \(\max(0,-H(a,a))\). Give bins outside this band zero expense.

Round each diagonal lower bound down and each negative expense upper bound up to a multiple of \(10^{-4}\). Denote the resulting nonnegative arrays by \(d_i\) and \(g_i\). Sage computes exactly
\[
 \frac1{1024}\sum_i d_i=\frac{1588399}{1024000},\qquad
 \frac1{1024}\sum_i g_i=\frac{214471}{204800},\qquad
 \frac1{1024}\sum_i(d_i-g_i)=\frac{129011}{256000}.
\]
The numerical partition concerns \(x\). The bounds within each bin already cover every allowed \(t\).

## Summing against the actual squarefree mask

Put \(\rho=1/\zeta(2)\) and \(Q(y)=\sum_{n\le y}\mu(n)^2\). For \(y\ge1\), summing \(\mu(n)^2=\sum_{d^2\mid n}\mu(d)\) yields
\[
 |Q(y)-\rho y|\le \lfloor\sqrt y\rfloor
       + y\sum_{d>\lfloor\sqrt y\rfloor}d^{-2}\le 3\sqrt y .
\]
The bound also holds on \(0\le y<1\). Thus every bin contains \(\rho B/1024\) squarefree integers with error at most \(6\sqrt B\). The mass is counted in the actual integer bins, including their endpoints as specified. The weights \(d_i-g_i\) can have either sign, so the total error is bounded using \(\sum_i|d_i-g_i|\le\sum_i(d_i+g_i)\). This gives
\[
 \Delta(t)-N_2(t)\ \ge\
 \rho\frac{129011}{256000} B-\frac{3991131}{250}\sqrt B .
\]
Finally \(\zeta(2)\le\sum_{n\le5}n^{-2}+1/5<5/3\), so \(\rho>3/5\). For \(\sqrt B\ge10^7\), the right side exceeds \(3B/10\). The final comparison is also verified in rational arithmetic. Run **sage -python diagonal_bins.py** to reproduce the certificate.
