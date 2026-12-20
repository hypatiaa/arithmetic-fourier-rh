# Two twists, one Fourier switch

[Explore the two curves](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/bsd-hecke/) · [BSD papers and benchmarks](COMPARISON.md) · [Congruent numbers through 10,000](CONGRUENT.md) · [Area one](DESCENT.md)

For $E_n:y^2=x^3-n^2x$, compare $n=17$ and $34$. The two-tooth Fourier instrument supplies **exactly the change of sign** between their coefficient sequences. The geometry of the base curve supplies the amplitudes. In this pair the same coefficient transformation takes a curve of rank zero to one of rank two. Rank is determined separately below.

## 1. Gaussian integers give the coefficients

Write $K=\mathbb Q(i)$. On odd ideals the congruent number curve $E_1$ uses the Hecke character that takes the primary generator $\alpha\equiv1\bmod(1+i)^3$. This is a character of infinity type $(1,0)$, distinct from a finite Dirichlet character. See [Watkins, §4.1, p. 7](https://www.numdam.org/item/PMB_2011____119_0.pdf#page=7). The twist multiplies this generator by the quadratic symbol $(n/N\mathfrak a)$ for odd ideal norm, zero when the norm shares a prime with $n$.

For an odd split prime $p\nmid n$, choose $p=a^2+b^2$ with $a$ odd, $b>0$ even and $a+b\equiv1\bmod4$. The two contributions are the primary conjugates $a\pm bi$ times $(n/p)$. Thus the trace is $2a(n/p)$. The twist rule can also be seen without complex multiplication. Substitute $x=nu$ into the point-count character sum. The cubic becomes $n^3(u^3-u)$, giving the multiplier $(n/p)$.

At $p\equiv3\bmod4$, the good trace is zero by pairing $x$ with $-x$. The ideal above $p$ has norm $p^2$ and primary generator $-p$. Its Euler factor is $1/(1+p^{1-2s})$. A zero trace at an inert prime does not remove its square. For the two curves here the bad primes 2 and 17 are additive. Their factors are 1.

For odd $k$ sum the primary generators of norm $k$, weighting by $(17/k)=(k/17)$. This computes the coefficient of $E_{17}$ including zero when $17\mid k$. Multiplying the sum by $\chi_8(k)=(2/k)$ gives the coefficient for $E_{34}$. Both coefficients vanish at even indices. Equivalently, twisting every good local root by $\chi_8(p)$ multiplies its degree-$j$ homogeneous coefficient by $\chi_8(p)^j$. This proves the transfer for **all indices**, beyond the finite test.

## 2. Read the switch on the instrument

Use the paired gearbox of FVLT §II.5 with $m=2$, $N=8$, $t_1=1$, $t_2=2$, and unit radius. Here $s$ is the instrument input in half-turns, distinct from the complex argument of an L-function. The teeth have labels 6 and 10. Their sum is

$$
F(s)=e^{\pi i\,6s/8}+e^{\pi i\,10s/8}
=e^{\pi i s}\left(e^{-\pi i s/4}+e^{\pi i s/4}\right).
$$

For odd integer $s=k$, remove the carrier and divide by $\sqrt2$. Explicitly gate even indices to zero. On the odd residues $1,3,5,7$ this gives $+1,-1,-1,+1$, respectively, by the supplementary law for 2. The parity gate matters because the ungated comb is nonzero at multiples of four.

$$
a_k(E_{34})=\chi_8(k)a_k(E_{17}),\qquad
\chi_8(k)=\mathbf1_{k\ {\rm odd}}\,e^{-\pi i k}F(k)/\sqrt2.
$$

This is a linear readout of the two teeth. Squared magnitude alone loses the sign. The [saved instrument readings](comb.json) have exact rational phase addresses and rounded complex endpoints. The algebra above gives the sign exactly. This application of the pair makes no changes to the FVLT kernel.

| Prime | Primary generator | Trace on 17 | Trace on 34 |
|---:|---|---:|---:|
| 5 | $-1+2i$ | 2 | −2 |
| 13 | $3+2i$ | 6 | −6 |
| 41 | $5+4i$ | −10 | −10 |

At 5, going to the square erases the twist difference. On both curves $a_{25}=2^2-5=-1$, while the Frobenius power sum $A(25)=2^2-2(5)=-6$. Use the latter in a logarithmic derivative. [The BSD comparison](COMPARISON.md) derives the asymptotic half-unit bias from confusing them.

### What a similarity score misses

Take one coordinate per prime below 32,768 in increasing order, using the unweighted integer traces. Both vectors have squared norm 53,818,660. Their dot product is −797,756, so the raw cosine is about **−0.014823**. Multiply the 17 vector coordinatewise by the predetermined sign above and the dot product becomes 53,818,660. The transformed cosine is **1 exactly**. Both vectors vanish at 2, so the even gate loses no energy here.

This is a test of a specific arithmetic transformation on two curves. The coordinates are explicit, and the sign rule comes from the twist before looking at the data. A search by raw proximity would miss this relationship. Whether learned representations can recover such transformations across unrelated theorems remains a separate question.

## 3. Rank by independent arithmetic

**17.** [Tunnell’s necessary condition](https://doi.org/10.1007/BF01389327) fails. The signed coefficient is $4-16/2=-4$. Thus 17 is not a rational right-triangle area. A rational point with nonzero $y$ would supply such a triangle, so only the four 2-torsion points remain and the rank is zero.

**34.** The coefficient is $4-8/2=0$. The point $(-2,48)$ gives a right triangle with sides $24,17/6,145/6$. The proof of rank two uses the [classical 2-isogeny descent formula, Appendix, Theorem 2](https://bpb-us-w2.wpmucdn.com/web.sas.upenn.edu/dist/0/510/files/2019/02/pizza_2018-03-16-1qh96yq.pdf#page=27). For $y^2=x^3+bx$ and the dual curve with coefficient $-4b$, the two descent image sizes multiply to $2^{r+2}$. The squareclass map takes the identity to 1, the origin to $b$, and any other point to its $x$-class. Squarefree representatives divide the corresponding coefficient.

* With $b=-1156$, the points $(0,0),(34,0),(-2,48)$ give $-1,34,-2$. These generate all eight possible signed classes supported on 2 and 17.
* On the dual $b'=4624$, $x$ cannot be negative. The point $(17,289)$ gives class 17. The two remaining candidates $d=2,34$ would require $w^2=du^4+(4624/d)v^4$ with coprime integers $u,v$. Modulo 16 the right side is 2, 8, or 10, none a square. The dual image therefore has size two.

Consequently $2^{r+2}=8\cdot2$ and $r=2$. [Finite checks](descent.py) verify the points, generated classes, and local exclusion. The descent theorem is a cited input. No general BSD or GRH result is required for these two ranks.

## 4. What RH contributes

The [elliptic RH manuscript, Corollary 1.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L356-L378) isolates **analytic** multiplicity. Write $T=\log X$, $A(p^j)$ for the sum of powers of the local roots, and $N_E$ for the curve conductor. Its triangular sum is

$$
W=-\sum_{p^j<X} (T-j\log p) A(p^j)\log(p)/p^j.
$$

With the elliptic critical-line assertion, a central zero contributes $T^2/2$ and each pair of ordinates $\pm u$ away from zero contributes $2(1-\cos(Tu))/u^2$. The normalized statistic after removing the linear term is $2(W-(\log(2\pi/\sqrt{N_E})+\gamma)T)/T^2$. Reading its limit as algebraic rank requires a rank theorem. The [Dedekind input](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L10219-L10245) treats prime ideals of auxiliary fields. It enters the authors’ argument for elliptic RH. Tunnell’s finite count by itself tests central vanishing, with no control of the other zeros.

[Windows](windows.csv) use conductors 9,248 and 18,496 as inputs. At $X=2^{20}$ the corrected numbers are **0.039481** and **2.012124**. No rounding argument certifies rank. A separate diagnostic uses root number +1 for each and evaluates the central sum $2\sum_{k\le M}a_k e^{-2\pi k/\sqrt{N_E}}/k$. The two cutoffs and outputs are in [hecke.json](hecke.json). The tiny residual for 34 is numerical. Its exact vanishing comes from the theta coefficient.

## Reproduce

Python 3 with NumPy and mpmath. Run in this directory with assertions enabled. The programs use local files and regenerate their tables.

~~~sh
python replay/audit_exact.py
python replay/audit_analytic.py
python replay_rz1.py
python compare.py
python check.py
python hecke.py
python descent.py
~~~

[Prime counts](primes.csv) cover all 3,512 primes below 32,768 per curve. The check separately sums Gaussian ideals and builds ordinary coefficients from the Euler recurrences through index 32,767. The [congruent-number table](counts.csv) covers 6,083 squarefree inputs, with 396 explicit rational witnesses. The finite calculations do not validate the general December proof. [Source versions and hashes](upstream.json) · [Public file checksums](SHA256SUMS.txt).
