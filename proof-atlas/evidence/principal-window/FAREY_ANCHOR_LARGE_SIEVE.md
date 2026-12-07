# A joint bound for the actual Farey anchors

The principal-window Mertens theorem, Pólya–Vinogradov, and the primitive-character large sieve give the **full FAR-25 weighted anchor estimate**, including composite denominators. This is a written derivation. It uses the Mertens bound already obtained from Alpöge’s principal window. It takes no RH, GRH, or twisted Mertens assumption. The finite sector identities and the Mertens input have Lean proofs. Scout kernel-checked the joined principal-window theorem during compilation and in a [standalone replay](https://github.com/hypatiaa/FVLT/blob/abbd8b3a93abee7c4c02212da4ee1d5d91560a12/Lean/projects/square-root-cancellation/farey-anchor-sieve/SCOUT_PRINCIPAL_FAREY_KERNEL.log). [Lean declarations and Scout replay](index.html#farey-lean)

[Principal-window Mertens theorem](https://github.com/hypatiaa/FVLT/blob/deb26a3905cb970c061850d12080239f3b73f903/Lean/projects/square-root-cancellation/principal-window/PrincipalBand.lean#L14) · [Composite sector identities](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/324e47d80738ddc74909b47e4b6b110acb19b429/proof-atlas/evidence/farey-fvlt-20261204/index.html) · [FAR-25 estimate and endpoints](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/324e47d80738ddc74909b47e4b6b110acb19b429/proof-atlas/liu-minimal/evidence/20261204-replays/2510-farey-loss/REPORT.md#6-remaining-analytic-estimate-needed-after-summing-over-growing-denominators)

## Exact weighted energy

Use the positive inclusive Farey count through order \(N\), with \(1/1\) included and \(0/1\) excluded. Let \(D_N(a/q)=R_N(a/q)-m_Na/q\), where \(m_N=\sum_{d\le N}\varphi(d)\). We bound the stronger sum over **all** \(2\le q\le N\):

\[
\mathcal A_N=\sum_{2\le q\le N}\frac1q\sum_{a\in(\mathbb Z/q)^\times}|D_N(a/q)|^2\ll_\epsilon N^{2+\epsilon}.
\]

The normalization in the exact block identity is \(\varphi(q)/q\) times the sum of squared unit-character coefficients. The principal and nonprincipal even coefficients vanish for \(2\le q\le N\). For each odd character \(\chi\) of primitive conductor \(f\), only gcd sectors \(g\mid q/f\) contribute. Put \(r=q/g=fh\). Write \(\xi\) for the primitive character modulo \(f\) inducing \(\chi\), and \(\xi_r\) for its lift to modulus \(r\). The corresponding sector amplitude is

\[
W_r(\xi_r)\sum_{\ell\le N/g}M(\lfloor N/(g\ell)\rfloor)\,\xi_r(\ell),
\qquad W_r(\xi_r)=-\frac{1}{r\varphi(r)}\sum_{1\le a\le r}a\,\overline{\xi_r(a)}.
\]

The amplitudes for a given \(\chi\) are added before squaring. Cauchy–Schwarz bounds their squared sum by the sum of their squares times the number of supported sectors, which is at most \(\tau(q)\). This pays for every cross term and costs only \(N^{o(1)}\). Discarding the factor \(\varphi(q)/q\le1\) gives an upper bound. [Exact block statement](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/324e47d80738ddc74909b47e4b6b110acb19b429/proof-atlas/evidence/farey-fvlt-20261204/farey/FareyBlock.lean#L9) · [Supported-sector Cauchy–Schwarz bound](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/324e47d80738ddc74909b47e4b6b110acb19b429/proof-atlas/evidence/farey-fvlt-20261204/farey/ConductorSupport.lean)

## Conductor weight and the imprimitive terms

Since \(f>1\), \(\xi\) has zero mean over its period. Inclusion–exclusion for \((a,h)=1\), followed by summation over full periods, gives the exact factorization

\[
W_r(\xi_r)=\frac{\varphi(f)}{\varphi(r)} W_f(\xi)\prod_{p\mid h}(1-\overline{\xi(p)}).
\]

Indeed for each \(d\mid h\), the sum of \(a\overline{\xi(a)}\) over \(d\mid a\le fh\) is \(h\overline{\xi(d)}\sum_{b=1}^{f} b\overline{\xi(b)}\). The primitive Pólya–Vinogradov estimate and partial summation give \(|W_f(\xi)|\ll \sqrt f\log(2f)/\varphi(f)\). As \(2^{\omega(h)}\le\tau(h)\), it follows for \(r\le N\) that

\[
|W_r(\xi_r)|^2\ll_\delta N^\delta\frac{f}{r^2}=\frac{N^\delta}{f h^2}\qquad(\delta>0).
\]

For the Mertens convolution, use \(\xi_r(\ell)=\xi(\ell)1_{(\ell,h)=1}\) even when \(f,h\) share primes. The expanded twist is

\[
\sum_{d\mid h}\mu(d)\xi(d)\sum_{m\le N/(gd)} M(\lfloor N/(gdm)\rfloor)\xi(m).
\]

Cauchy–Schwarz costs at most \(\tau(h)\). For fixed \(g,h,d\), the inner coefficient sequence is independent of \(f\). This lets the large sieve average over actual primitive conductors. [Pólya–Vinogradov, Theorem 17.1](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf#page=242)

## Summing over all denominators

Put \(Z=\lfloor N/(gd)\rfloor\). For every \(\delta>0\), the principal-window bound gives

\[
\sum_{m\le Z}|M(\lfloor Z/m\rfloor)|^2\ll_\delta Z^{1+\delta}.
\]

Use the Mertens estimate with exponent \(1/2+\delta/2\), then sum \(m^{-1-\delta}\). For conductors \(F\le f<2F\), the weight \(1/f\) and the large sieve cost at most a constant times \((F+Z/F)\) times this square sum. The usual \(f/\varphi(f)\) in the large sieve only enlarges its nonnegative left side. Sum over dyadic \(F\) up to \(N/(gh)\). The sums of \(F\) and \(1/F\) are bounded by \(2N/(gh)\) and 2, respectively. Thus the contribution for fixed \(g,h,d\), after placing all arbitrarily small power losses in \(N^{\epsilon}\), is at most a constant times

\[
\frac{N^\epsilon}{h^2}\left(\frac N{gh}+Z\right) Z
\;\le\; \frac{2N^{2+\epsilon}}{g^2 h^2}.
\]

There is exactly one induced character at \(q=gfh\) for each eligible primitive \(\xi\), so this counts the supported sectors in the block sum. The further relaxation to all \(g,h\ge1\) and all \(d\mid h\) costs the convergent series \(\sum_g g^{-2}\sum_h\tau(h) h^{-2}=\zeta(2)^3\). This proves \(\mathcal A_N\ll_\epsilon N^{2+\epsilon}\). Restricting its nonnegative summands to the original FAR-25 tail gives the stated target with its own threshold and endpoint convention. [Primitive-character large sieve](https://kskedlaya.org/ant/chapter-18.html)

The remaining independent estimate is the Mertens square sum or a substitute bound for those same coefficient sequences. The classical averaging above uses that square-sum estimate as its input. It gives a route to the atlas node from the principal window, while the Farey route to that input remains an independent question.

## Exact Sage check of the conductor formulas

SageMath 10.9 on Nucleus enumerated the positive Farey fractions at order 72 and checked 31 denominators. All 287 sector checks passed, including 136 sectors with \(h>1\). This compared the conductor factorization of \(W_r\), the imprimitive twist expansion, and the resulting weighted energy with the direct rank computation in exact cyclotomic arithmetic. This check covers the finite formulas. The uniform estimate follows from the written large-sieve argument above. [Sage replay](check-farey-anchor.sage)
