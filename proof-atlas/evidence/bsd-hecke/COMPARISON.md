# What the December BSD papers measure, and what our curves already measure

19 December 2026 · Public comparison of OpenAI Math family 386 with RZ1 and 37a1

**The common input is an exact point count. The closest match in output is the October paper.** Our two benchmarks ask how large the first nonzero Taylor coefficient is relative to the arithmetic factors. December’s rank paper asks which coefficient comes first, at arbitrary rank. The same local Euler polynomial supplies data for both questions. The two calculations diverge as early as the square of a good prime.

## The five papers

I checked the theorem statements, proof outlines, normalizations, and selected arguments, including the weighted sum and the use of the packing theorem. These are the authors’ claims. I did not audit the 2,663 pages end to end or compile Lean.

| Download | What to read | Relevance |
|---|---|---|
| [Rank over Q](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) · 896 pp. | Thms. 1.1–1.3, pp. 1–11, Chs. 7, 15, and 16 | Two inequalities connect the height lattice and central multiplicity. Cor. 16.1 gives the weighted count below. |
| [Finiteness of Sha](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) · 606 pp. | Thm. 1.1, §1.3, Thm. 4.4 | Bounds orders of classes for abelian varieties over number fields. The packing method has a separate use in the rank proof. |
| [Elliptic RH and symmetric powers](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) · 988 pp. | Thms. 1.1 and 1.3, Cor. 1.4, pp. 1–3 | Converts cancellation of Frobenius traces into zero-location information. The explicit formula then isolates central multiplicity. |
| [Tate for divisors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) · 79 pp. | Main Theorem, Thm. 1.1, §§1.1–1.3 | The full BSD conclusion here is over global function fields. Our two curves are over Q. |
| [Low Selmer corank](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf) · 94 pp. | October 7 edition, Thm. 1.1 and (1.1)–(1.5), pp. 3–5 | Gives exactly the period, regulator, and leading-term conventions needed to compare our quotients. |

[Upstream release](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md#december-19-2026) · [Git paths and blob IDs](upstream.json)

## 1. One local polynomial, two different sequences

At a good prime let $a_p=p+1-\#E(\mathbb F_p)$ and $P_p(z)=1-a_p z+pz^2=(1-\alpha z)(1-\beta z)$. Our arithmetic–Fourier calculation expands the reciprocal. The [37a1 calculation](compare.py) assembles the resulting coefficients multiplicatively. The December weighted sum uses a logarithmic derivative instead.

$$
\frac{1}{P_p(z)}=\sum_{j\ge0}a_{p^j}z^j,\qquad
-\frac{zP'_p(z)}{P_p(z)}=\sum_{j\ge1}A(p^j)z^j.
$$

Thus $A(p^j)=\alpha^j+\beta^j=p^j+1-\#E(\mathbb F_{p^j})$. Multiplication by $1-pz^2$ in the first series gives $1$ plus the second. Hence

$$
A(p)=a_p,\qquad A(p^j)=a_{p^j}-p\,a_{p^{j-2}}\quad(j\ge2).
$$

**We already have enough local information to compute their input.** At a good prime the same recurrence starts with 1 for the reciprocal series and 2 for the trace sequence. At a bad prime the inverse Euler polynomial has degree at most one, and both positive-power sequences equal $a_p^j$. Use zero at RZ1’s additive prime 2 and $(-1)^j$ at 37a1’s nonsplit prime 37.

A direct check over $\mathbb F_{25}=\mathbb F_5[u]/(u^2-2)$ gave the same outcome on both curves.

| Quantity | RZ1 | 37a1 |
|---|---:|---:|
| Points including infinity over $\mathbb F_5$ | 8 | 8 |
| Points including infinity over $\mathbb F_{25}$ | 32 | 32 |
| $a_5$ | −2 | −2 |
| Our $a_{25}=a_5^2-5$ | −1 | −1 |
| Their $A(25)=a_5^2-10$ | −6 | −6 |
| Rank from the respective local arguments | 0 | 1 |

The example immediately after Cor. 16.1 uses $y^2=x^3-34^2x$. Since $34^2\equiv1\bmod 5$, its reduction is exactly RZ1’s at this prime. For 37a1 the matching count follows from enumerating its own equation. Even the agreement over all extensions of this one finite field cannot distinguish the two rational ranks.

## 2. What the Fourier comparison actually gives

Put $T=\log X$. With **all** finite primes included, the December statistic is

$$
W_E(T)=-\sum_{p^j<e^T}(T-j\log p)\frac{A(p^j)\log p}{p^j},
\qquad b_E=\log(2\pi/\sqrt{N_E})+\gamma.
$$

[Elliptic RH, Cor. 1.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=3) gives $W_E(T)=r_{\rm an}T^2/2+b_ET+O_E(1)$. [Rank, Cor. 16.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf#page=889) replaces analytic rank by algebraic rank **after** proving equality. The rank introduction also uses a good-prime-only limit. Omitting bad primes there is harmless for the limit but can alter the linear term here.

The weight is the overlap of two intervals of length $T$ separated by $j\log p$. Its Fourier transform at frequency $u$ is $|\int_0^T e^{iux}dx|^2$, equal to $T^2$ at zero and $2(1-\cos Tu)/u^2$ elsewhere. In the paper’s integrated explicit formula, a central zero contributes $T^2/2$ per multiplicity. Paired off-center ordinates on the critical line have bounded combined contribution after summation. **Zero location and multiplicity are separate results.**

Our [phase formulas](local/phases.json) use the log shift through $e^{it\log p}$. The paper also has a curve-specific phase $a_p=2\sqrt p\cos\theta_p$ at good primes. Its $2\cos(j\theta_p)$ is an arithmetic trace after normalization. A freely varied log phase and a Frobenius phase serve different roles. The Clifford lift and point register display or record encounters. They do not supply the global intersection estimates.

### The numerical comparison

I counted points for all 3,512 primes below 32,768 on each curve, formed 3,589 prime powers per curve, and checked the trace conversion using integer arithmetic. The sums below use floating point. The corrected statistic is $2(W_E-b_ET)/T^2$. The last column deliberately substitutes the ordinary coefficients, keeping everything else fixed.

| Curve | $X$ | $2W_E/T^2$ | Corrected | Wrong sequence |
|---|---:|---:|---:|---:|
| RZ1 | 128 | 0.175394 | −0.105818 | −0.251784 |
| RZ1 | 2,048 | 0.142183 | −0.036770 | −0.238295 |
| RZ1 | 32,768 | 0.106333 | −0.024899 | −0.277608 |
| 37a1 | 128 | 1.140055 | 0.888765 | 0.731060 |
| 37a1 | 2,048 | 1.113314 | 0.953402 | 0.747390 |
| 37a1 | 32,768 | 1.095423 | 0.978154 | 0.739514 |

[All six cutoffs](triangular.csv) · [Exact and numerical checks](checks.json) · [Code](compare.py). No rank was supplied to the calculation. The remainder has no certified finite bound here, so rounding these numbers would not prove a rank. The negative finite estimate on RZ1 illustrates the issue.

### Why the wrong sequence shifts the answer by half a rank

This is a direct consequence of the conversion above, independent of the claimed BSD proof. For a good prime the error at its square is exactly $p$. Its contribution to the unnormalized difference $W_{\rm wrong}-W_E$ summed over good primes is

$$
-\sum_{p<e^{T/2},\,p\nmid N}(T-2\log p)\frac{\log p}{p}
=-\frac{T^2}{4}+O_E(T).
$$

Indeed, integrate $\sum_{p\le e^v,p\nmid N}\log p/p=v+O_E(1)$ from 0 to $T/2$ and multiply by $-2$, using [Mertens’ first theorem](https://www.ma.ic.ac.uk/~bin06/M34PM16-Analytic-Number-Theory/m3pm16l13.pdf). For $j\ge3$, Hasse gives $|p a_{p^{j-2}}|\le(j-1)p^{j/2}$. The double sum of $(j-1)(\log p)p^{-j/2}$ converges, so these higher powers cost only $O(T)$. The bad primes contribute no difference. Thus

$$
\frac{2(W_{\rm wrong}-W_E)}{T^2}=-\frac12+O_E(1/T).
$$

The square correction survives normalization. This concerns importing our coefficients into the December formula. Our original $L$-value and derivative sums use the correct coefficients for their own purpose.

## 3. Where the general proof adds mathematics

The decisive step is the comparison between the rank of a height pairing and a coefficient of growth in a count of sections. The authors use congruences on one common space of sections to combine local Frobenius graphs living over different primes. This is how a point count enters the geometry, beyond computing a list of traces.

* **Points imply vanishing** (rank Thm. 1.2, Chs. 2–7). Translate nested spaces of sections by independent rational points. In a basis orthonormal for the canonical height, each direction contributes one unit of trace. Two estimates on the change in height give, schematically, $2m\le m+\mathcal Q+o(1)$. The averaged local correction tends to analytic rank. This gives $m\le r_{\rm an}$.
* **Vanishing implies points** (Thm. 1.3, Chs. 8–15). The central order appears as a quadratic coefficient in a loss of dimension. Varying conditions jointly recovers cross terms and Gram matrices. The authors turn orthogonal translation directions into points via packing at one prime, Frobenius compatibility at other primes, and a slope bound forcing a kernel in characteristic zero. Rationality and independence require further arguments. This gives $r_{\rm an}\le r_{\rm alg}$.
* **What comes from the other papers.** The elliptic RH manuscript compares global height bounds and local intersections to control weighted trace sums. The rank construction also invokes the Sha paper’s packing theorem 4.4. The [rank paper, pp. 10–11](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf#page=10) explicitly separates this use from Sha finiteness. In the [Sha argument, §1.3](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf#page=3), multiples of a hypothetical large-order class define filtrations. Packing forces two close together, while the torsor of their difference forces separation. Bounding orders, together with finite descent, yields finiteness. This does not compute the cardinality for either benchmark.
* **Two uses of Tate.** Our T4 reduction calculation reconciles local reduction, the minimal model, conductor, Tamagawa factors, and differential over Q. The [positive-characteristic paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) starts from Frobenius-invariant divisor classes on surfaces. A putative missing class yields Brauer classes of growing order and an obstruction to gluing. The passage through surface results to function-field BSD cannot be applied to our curves just because they have reductions over finite fields.

**What to use in our instrument.** The stopping rule on p. 11 is especially useful. Given the rank theorem, $m$ certified independent points and a certified nonzero Taylor coefficient $c_k$ give $m\le r_{\rm alg}=r_{\rm an}\le k$. When $m=k$ we are done with rank. No numerical declaration that earlier coefficients vanish is needed. The regulator still requires a full lattice basis. Independent points spanning a subgroup of index $d$ give a determinant too large by $d^2$. This is exactly why the 37a1 saturation check matters.

## 4. The stronger match for our two benchmarks

[October, Thm. 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf#page=3) uses the uncompleted $L$-function with every finite Euler factor, the integral of the absolute minimal differential over **all** real components, and $H(P)=\lim 4^{-n}h_x(2^nP)$. Its pairing has $B(P,P)=H(P)$, and the empty rank-zero determinant is 1. These agree with our conventions. With $r$ the common rank, its equation (1.3) uses

$$
Q_E=\frac{L^{(r)}(E,1)}{r!}
\frac{|E(\mathbb Q)_{\rm tors}|^2}{\Omega_E\,\operatorname{Reg}_E\prod_p c_p}.
$$

The paper compares valuations of this quotient to those of the Sha order. Its odd-prime argument in the non-CM case combines nonnegative discrepancies with a twist-pair sum equal to zero. It treats the two-primary input and CM case separately. This is the missing arithmetic identification in a numerical comparison near one.

| | RZ1 | 37a1 |
|---|---|---|
| Curve | $y^2=x^3-x$ | $y^2+y=x^3-x$ |
| Algebraic side | Fermat descent, rank 0, torsion order 4 | $P=(0,0)$ of infinite order, trivial torsion, saturation, and the cited rank-one theorem |
| Analytic side | Sign +1, split exponential series, $L(E,1)\approx0.65551439$ | Sign −1 gives a central zero. The exponential-integral series gives $0.305978<L'(E,1)<0.306022$ under the recorded inputs. |
| Local factors | $N=32$, $c_2=2$, regulator 1 | $N=37$, $c_{37}=1$, regulator $H(P)$ after the basis proof |
| Quotient | $8L(E,1)/\Omega_E$ | $L'(E,1)/(\Omega_E H(P))$ |
| Local standing | The draft reference interval is $[1-2\cdot2^{-256},1+2^{-256}]$. Its file explicitly labels it a reference calculation. | The reviewed bound is $0<Q_E<31/20$. The high-precision display has no evidentiary role. |

For a concrete normalization check, the local factor at 37 on 37a1 is $(1+37^{-s})^{-1}$. Removing it multiplies the first nonzero Taylor coefficient by $38/37$ without changing its index. A harmless choice for rank would change the quotient.

**What follows if we use the October theorem?** The Kummer sequence gives $s_\ell=r_{\rm alg}+\operatorname{corank}_{\mathbb Z_\ell}\Sha[\ell^\infty]$. The usual analytic-rank-zero/one Gross–Zagier–Kolyvagin results invoked in [December §1.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf#page=2) supply rank equality and finite Sha in these cases. Thus the required full Selmer coranks would be 0 and 1, without invoking the December general rank or finiteness claims. With the October theorem, $Q_E=|\Sha|$ is a positive integer. For **37a1**, the reviewed bound then forces $|\Sha|=1$. For **RZ1**, the replayed bounds give the same implication subject to the recorded analytic and period inputs. The replay checks arithmetic consistency and leaves the reference file’s draft standing intact. No change to either project’s conditional status is implied.

[RZ1 method](DESCENT.md) · [37a1 exact arithmetic](replay/audit_exact.py) · [37a1 analytic bounds](replay/audit_analytic.py). For the derivative tail use the exact $2^{-29}$, since the printed short decimal rounds downward.

## 5. Verification and reproduction

* The [family 386 scope guide](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) reports formalization of rank over Q, Sha finiteness, elliptic RH, function-field BSD, and the stated surface cases. It excludes higher symmetric powers and the unrestricted Tate extension. I inspected the [solution entry point](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean) and [Comparator configuration](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/BSD.json). I did not independently check the proof graph or establish formal verification of the October formula.
* All five PDFs matched Git blob IDs at [25d68c07](https://github.com/openai/math/commit/25d68c071b4859f800ddbe07a3d51f37830104d2). [SHA-256 inventory](SHA256SUMS.txt) covers the saved files except itself. The upstream index includes pinned links and checksums. The replay uses public extracts of the input tables.
* [RZ1 arithmetic replay](replay/RZ1-arithmetic.json) reused the [independent Python functions](replay/rz1-independent.py) from the same package as the reference data. The three split sums for $L(E,1)$, two sign tests, and three outward-rounded quotients reproduced the reference endpoints exactly. The program also checked the four descent identities, torsion order 4, and type III with $c_2=2$. This was an arithmetic replay, with no viewer or packet certification.
* The exact and analytic 37a1 audit scripts ran in a separate directory. Both JSON results matched the original bytes and [audit digests](local/audit-pins.sha256). The independent point counts agreed with all ten bridge rows, and all thirty ordinary coefficients matched [the saved table](local/37a1-results.json). Separate 250-term numerical evaluations landed inside the reviewed 37a1 bracket and the three RZ1 reference intervals. The numerical runs do not certify the intervals.
* To repeat from this folder with Python, NumPy, and mpmath, run the following commands. The comparison reads the included local snapshots. The upstream documents, project packages, and original audit outputs remain untouched.

~~~powershell
python replay_rz1.py
python replay/audit_exact.py
python replay/audit_analytic.py
python compare.py
~~~
