# The averaged Möbius band and large divisor products

3 December 2026 · Written proof and exact finite checks

Let \(c(n)=\mu(n)1_{(n,6)=1}\) and \(V(x)=\sum_{x/2<n\le x}c(n)\). A fixed dyadic average of \(V\) allows a larger unconditional rounding estimate than the original square shell. One average controls all divisor products through \(x^{3/4}\) at a cost \(O(\sqrt x\log(2x))\). For any fixed \(\delta>0\), enough iterations control all products through \(x^{1-\delta}\) at the same scale. An upper bound on the remaining signed off-diagonal term is equivalent to RH. The density square has a favorable sign in that implication.

## One average

Define
\[
U(x)=\frac1x\int_x^{2x}V(t)\,dt,\qquad B=\lfloor\sqrt{2x}\rfloor,
\qquad A(B)=\sum_{a\le B}\frac{c(a)}a.
\]
Let \(C(y)=\#\{k\le y:(k,6)=1\}\). For \(x\ge8\) the fixed pair cutoff \(B\) works across the entire averaging interval. In the [common-interior identity](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/b6fefe75265b228fcd2fee7fa0879b0e388fb54a/proof-atlas/square-root-cancellation/quotient-walk/QuotientInterior.lean), the divisor-convolution proof applies with any cutoff \(B\) such that \(B\le t/2\) and \(t<(B+1)^2\). Indeed, set \(u(n)=1_{(n,6)=1}\) and \(c_0=c1_{[1,B]}\). The convolution \(u*(c-c_0)*(c-c_0)\) vanishes through \(t\), and \(u*c=\delta_1\) gives \(c=2c_0-u*c_0*c_0\) there. Summing over \((t/2,t]\) removes \(c_0\) and gives
\[
V(t)=-\sum_{a,b\le B}c(a)c(b)[C(t/(ab))-C(t/(2ab))].
\]

Put \(\rho(y)=C(y)-y/3\). The identity \(C(y+6)=C(y)+2\) makes \(\rho\) periodic with period six. Its integral over one period is zero, because the integral of \(C\) from 0 to 6 is 6. With \(F(y)=\int_0^y\rho(v)\,dv\), the formulas on one period are
\[
F(y)=
\begin{cases}
-y^2/6 & 0\le y\le1,\\
y-1-y^2/6 & 1\le y\le5,\\
2y-6-y^2/6 & 5\le y\le6.
\end{cases}
\]
Thus \(-1/6\le F\le1/2\). For a product \(q=ab\), integration gives the density \(x/(4q)\) and the exact residual
\[
r_x(q)=\frac qx\bigl[F(2x/q)-F(x/q)-2(F(x/q)-F(x/(2q)))\bigr].
\]
Each difference of \(F\) has absolute size at most \(2/3\). Also \(\rho\) lies in \([-2/3,2/3]\). This proves
\[
|r_x(q)|\le\min(4/3,2q/x),\qquad
U(x)=-\frac{x}{4}A(B)^2-\sum_{a,b\le B}c(a)c(b)r_x(ab).
\]

Retain the signs and write \(E_x=-\sum_{a,b\le B,\ a\ne b,\ ab>x^{3/4}}c(a)c(b)r_x(ab)\). For any real \(K\ge1\),
\[
\sum_{\substack{a,b\le B\\ab\le K}} |r_x(ab)| \le \frac{2K}{x}\sum_{a\le B}\lfloor K/a\rfloor
\le \frac{2K^2}{x}(1+\log B).
\]
At \(K=x^{3/4}\) this costs \(O(\sqrt x\log(2x))\). The remaining diagonal costs at most \(4B/3\). Consequently
\[
U(x)=-\frac x4 A(B)^2+E_x+O(\sqrt x\log(2x)).
\]
The earlier product-cutoff argument used unsmoothed counts with an \(O(1)\) error per pair and treated products through \(B\). Here each factor of a remaining pair exceeds \(x^{3/4}/B\ge x^{1/4}/\sqrt2\).

## Why the upper bound suffices

The exact Euler-factor identity \(M(x)=V(x)-V(x/3)\), with \(M(x)=\sum_{n\le x}\mu(n)\), gives for \(\Re s>1\)
\[
F_V(s)=\int_0^\infty V(x)x^{-s-1}\,dx=\frac1{s(1-3^{-s})\zeta(s)}.
\]
The Mellin transform of \(U\) on \((0,\infty)\) in the same convention is
\[
\frac{2^{s+1}-1}{s+1}F_V(s).
\]
The multiplier is entire with a removable singularity at \(-1\), and its zeros lie on \(\Re s=-1\). The integral over \((0,1)\) is entire, since \(U\) vanishes on \((0,1/2)\). Every zeta zero with real part greater than \(1/2\) therefore gives a pole of the continued transform of \(U\) over \([1,\infty)\).

Suppose \(U(x)\le Cx^\alpha\) for some \(1/2<\alpha<1\). Increase \(C\) if necessary on a finite initial interval. The Mellin transform of \(Cx^\alpha-U(x)\) over \([1,\infty)\) is a Laplace transform of a nonnegative function after \(x=e^v\). If its abscissa of convergence is finite, the real point at that abscissa is a singularity. To see this, suppose the transform is analytic at that point and expand about a nearby real point in its convergence half-plane. The Taylor coefficients for decreasing real argument are nonnegative integrals. Monotone convergence of that Taylor series would give a finite transform at a real point below the abscissa. The formula \(C/(s-\alpha)-F_U(s)\), up to the compact integral, is analytic at all real \(s>\alpha\). Indeed \(\zeta\) has no real zero for \(s>0\), as also follows on \((0,1)\) from the positive alternating eta series. Its pole at 1 gives a zero of the reciprocal. Thus the abscissa is at most \(\alpha\), or the transform already converges everywhere. This excludes every zeta zero in \(\Re s>\alpha\). Applying it for every \(\alpha=1/2+\varepsilon<1\) gives RH by reflection. The same proof with \(Cx^\alpha+U(x)\) works for a lower bound on \(U\).

In particular \(E_x\le C_\varepsilon x^{1/2+\varepsilon}\) for every \(\varepsilon>0\) suffices. The density square is nonpositive in \(U(x)\), and the displayed error fits this estimate. Conversely, RH implies \(V(x)=O_\varepsilon(x^{1/2+\varepsilon})\) by the ordinary Mertens criterion and the exact scale identity. Dyadic summation then gives the same bound for \(S_6(x)=\sum_{n\le x}c(n)\). The series \(\sum c(n)/n\) converges to zero by this bound, partial summation, and its Euler product as \(s\downarrow1\). Partial summation of the tail yields \(A(B)=O_\varepsilon(B^{-1/2+\varepsilon})\). The decomposition therefore gives \(|E_x|=O_\varepsilon(x^{1/2+\varepsilon})\) under RH. The one-sided criterion is a written deduction from the exact scale identity and the ordinary Mertens criterion.

## Repeated averaging

Write \(\mathcal A W(x)=\int_1^2 W(xy)\,dy\) and fix an integer \(m\ge1\). The Mellin multiplier for \(\mathcal A^m\) is the \(m\)th power of the same zero-free multiplier in \(\Re s>1/2\). The argument on the real abscissa therefore still applies. Take \(B_m=\lfloor\sqrt{2^m x}\rfloor\). For \(x\ge2^{m+2}\) the cutoff inequalities hold over the full interval \([x,2^m x]\).

The substitutions \(y_i=e^{v_i}\) show that the averaged residual at \(q\) is the integral against \(g_m(y)=\psi_m(\log y)\) of \(\rho(xy/q)-\rho(xy/(2q))\), where \(\psi_m\) is the \(m\)-fold additive convolution of \(1_{[0,\log2]}\). The weight \(g_m\) is supported in \([1,2^m]\). For \(m\ge2\), \(\psi_m\) is the piecewise polynomial
\[
\psi_m(v)=\frac1{(m-1)!}\sum_{j=0}^m (-1)^j\binom mj(v-j\log2)_+^{m-1}.
\]
Hence \(g_m\) is piecewise smooth with continuous derivatives through order \(m-2\), and its \(m\)th distributional derivative is a finite signed measure. This property also holds for \(m=1\), when \(g_1=1_{[1,2]}\). A mean-zero periodic function has a bounded periodic primitive, which can itself be centered to mean zero. Integrate \(m\) times by parts against such successive primitives of \(\rho\). This gives
\[
|r_{x,m}(q)|\ll_m \min(1,(q/x)^m).
\]
Specifically the integral of \(\rho(\lambda y)g_m(y)\) has absolute size at most \(\lambda^{-m}\) times the supremum of the centered \(m\)th primitive times the total variation of \(D^m g_m\). The two values of \(\lambda\) are \(x/q\) and \(x/(2q)\). The bound by a constant follows from the bounded discrepancy and the normalized averaging measure.

The same pair count now bounds the small-product error by \(O_m(x^{-m}K^{m+1}(1+\log B_m))\). Taking \(K=x^{1-1/(2(m+1))}\) gives \(O_m(\sqrt x\log(2x))\). The remaining diagonal costs \(O_m(\sqrt x)\) and the density is \(-(3/2)^m xA(B_m)^2/6\). For every fixed \(\delta>0\) one can choose \(m\) depending on \(\delta\) so that the discarded range includes \(q\le x^{1-\delta}\). Both factors in the retained off-diagonal pairs then exceed \(2^{-m/2}x^{1/2-\delta}\). At any fixed \(m\), an upper bound for the remaining signed term at \(O_{m,\varepsilon}(x^{1/2+\varepsilon})\) for every \(\varepsilon>0\) is RH-equivalent by the previous argument. The constants here depend on \(m\), which is fixed before taking \(x\) large.

## An obstruction to a bound from the matrix alone

For one average and \(z=q/x\in[1,2]\), the exact averaged count is \(2-z\), so \(r_x(q)=2-z-1/(4z)\). Put \(x=N^2\). When both factors lie in \((1.40N,1.41N]\), the residual is at most \(-17/200\). When both are in \((1.20N,1.25N]\), it is at least \(3/16\). Both boxes lie within \([1,B]^2\), and their products exceed \(x^{3/4}\) for large \(x\). The squarefree integers prime to six have counting function \((3/\pi^2)y+O(\sqrt y)\), so the actual support in each box has \(\gg N\) indices. Testing with a vector equal to one on a box and zero elsewhere gives a Rayleigh quotient of magnitude \(\gg N\) with the corresponding sign for the retained matrix with entries \(-r_x(ab)\) and zero diagonal. Its top eigenvalue is \(\gg\sqrt x\) and its bottom eigenvalue is \(\ll-\sqrt x\).

The same boxes defeat a bound that uses the active support and unit magnitudes alone. Set all signs in one box equal to one and set signs elsewhere on the active support independently to \(\pm1\) with equal probability. In the expected off-diagonal form only pairs inside the box survive. Its value has the box sign and magnitude \(\gg x\). There exists a sign choice on the full support achieving at least this magnitude in that direction, and the other box gives the opposite direction. A successful upper estimate must use information about the genuine Möbius signs among large factors.

## Exact finite checks

At integer \(x\), \(xU(x)=\sum_{t=x}^{2x-1} V(t)\). The direct computation interchanges this finite sum with the Möbius terms, using integer weights \(2n-x\) on \(x/2<n\le x\) and \(2x-n\) on \(x<n<2x\). The independent divisor-pair calculation uses the exact rational primitive and verifies the density, small products, remaining diagonal, and signed remaining off-diagonal sum. It checks the kernel directly against the unsmoothed integer counts for 4,774 cutoff-product pairs before the full comparisons. Displayed decimals are rounded after exact calculation.

| \(x\) | Active ordered pairs \(ab\le B\) | Active ordered pairs \(ab\le x^{3/4}\) | \(U(x)\) | Density | Small products | Remaining diagonal | Remaining off-diagonal |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 30 | 61 | −11.71400 | −12.26942 | −1.33874 | −1.02980 | +2.92396 |
| 10,000 | 108 | 392 | −14.86120 | −18.73087 | +0.57645 | −3.07138 | +6.36460 |
| 100,000 | 393 | 2,461 | −14.23541 | −33.00430 | +1.01932 | −9.90020 | +27.64977 |
| 1,000,000 | 1,400 | 15,193 | +1.98318 | −94.87163 | +1.40142 | −35.47773 | +130.93111 |
| 4,000,000 | 2,980 | 45,667 | −15.87886 | −22.66148 | +4.40693 | −66.68941 | +69.06511 |

The [Python checker](check_averaged_band.py) reproduces the table with `python check_averaged_band.py 10 73 1000 10000 100000 1000000 4000000`. The computation concerns one average. The repeated-average bound and upper-bound criterion are written proofs. The requested estimate on the signed off-diagonal sum of the large products remains open.

[Lean’s finite small-product inequality](SmallDivisorProduct.lean) checks the sum bound for any positive power of the product, given the per-pair decay from averaging. The integration that proves decay and the Mellin–Landau criterion are covered by the written argument above.
