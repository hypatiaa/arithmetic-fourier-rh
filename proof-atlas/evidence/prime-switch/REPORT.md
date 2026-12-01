# Where the atoms cancel in the dyadic Möbius band

The observable is $V(X)=\sum_{X/2<n\le X,\,(n,6)=1}\mu(n)$. The interval excludes its lower endpoint, including at even cutoffs. A new packing bound controls the endpoints of a whole family of opposite-sign pairs at every cutoff. The unpaired terms still carry a signed surplus. At the recorded peak they account for virtually all of it.

## Robin's original formula and the modified gearbox

The original GeoGebra shell is $N=n_1!-(\phi_3-\phi_1)$. Its teeth are $z_\pm=a_1 e^{\pi i s(Nt_1\pm t_2)/N}$. Here $s$ is a free real spin. The reverse factor search specializes it to $s=2$. With natural spin $s$, shell $N>0$, and integral nonnegative label $k$, the unit tooth has order $2N/\gcd(2N,ks)$. This explains exactly which specialization gives the factorial-stride order. [GeoGebra source record](https://github.com/hypatiaa/factorial-oracle/blob/42b9a47e99ff9d88f7a219f44994d01258ff5eb4/README.md) · [Spin readout](SpinReadout.lean)

For a squarefree denominator $n$, set $a=\gcd(n,y!)$ and $m=n/a$. The first factor contains precisely the prime factors of $n$ up to $y$. The second is the original oracle's $\operatorname{probe}(n,y)$ and contains precisely the remaining primes. The two are coprime and $\mu(n)=\mu(a)\mu(m)$. This identifies the labels used below with a quantity the factorial oracle already computes. [Oracle atom theorem](OracleAtoms.lean)

The modified readout uses the original two teeth, unit amplitude, and shared carrier $t_1$. Select the denominator shell by setting $\phi_3=n_1!+\phi_1-n$, and set the spacing control $t_2=a$. The shell identity is an algebraic address; the range of a particular saved UI slider is a separate implementation detail. Since $a/n=1/m$, the teeth become

$$
z_\pm(n;s)= e^{\pi i s t_1}\,e^{\pm\pi i s/m}.
$$

Consequently every denominator with the same remaining cofactor draws **the identical ordered pair of moving teeth**. This holds even at irrational spin. A positive and negative denominator in that group cancel componentwise at every real $s$. In the band ending at 7,777, the denominators $7,373=73\cdot101$ and $7,777=7\cdot11\cdot101$ have opposite signs. At $y=97$ their spacing controls are 73 and 77, their probes are both 101, and their two signed readouts cancel throughout the motion. [Gearbox pair theorems](GearboxPair.lean)

### What survives even after grouping every matching order

Let $H_m(X)$ be the signed sum of all denominators with probe $m$. After grouping, the coefficient of the ordered pair at that order is exactly $H_m(X)$. At $s=0$ either tooth gives $\sum_m H_m(X)=V(X)$. For a prime $X/2<p\le X$ with $p>y$, only $n=p$ in the band can have probe $p$, because every such $n$ is a multiple of $p$. Thus $H_p(X)=-1$. At the 2,739 peak with $y=97$, these prime orders alone give 2,072,132 in the sum of absolute order weights. The prime number theorem makes this obstruction of order $X/\log X$ for fixed $y$. Cancellation **between distinct orders** is therefore essential. At the other extreme, choosing $y\ge X$ puts the whole squarefree band into order one, whose signed coefficient is then exactly $V(X)$. Changing a common spin leaves the zero-spin target untouched. [Singleton prime-order theorem](PrimeOrder.lean) · [Prime-order replay](PRIME_ORDER_REPLAY.txt)

### The geometric source of π

Robin's revised oracle note records a segment on the $6!=720$ shell that numerically measures near π. It also specifies a classical polygon calibration beginning with the unit-circle hexagon: double the number of sides, using $\ell_{2n}=\sqrt{2-\sqrt{4-\ell_n^2}}$. The inscribed perimeter $n\ell_n$ tends to $2\pi$. The note separately gives Machin's arctangent formula for higher precision. These are distinct from the exact two-tooth identity, which uses Mathlib's π as an input. The phase uses $e$ through the complex exponential and $i^2=-1$ through rotation. Although $e$ and $\pi$ are transcendental, a rational number of turns always gives an algebraic root of unity. For nonzero integer $k$, positive integral $N$, and **algebraic irrational** $s$, the normalized tooth $e^{\pi i ks/N}$ is transcendental by Gelfond–Schneider applied to the value $(-1)^{ks/N}$. Equal-order cancellation in the modified readout holds in either regime. Robin's revised geometric construction, §§4.2–4.3 · [Transcendence theorem](https://math.stanford.edu/~ksound/TransNotes.pdf#page=8)

## A square-root bound for an actual part of the sum

Choose a prime cutoff $y\ge3$. Each squarefree $n$ coprime to 6 has a unique factorization $n=am$ with all primes of $a$ in $[5,y]$ and all primes of $m$ greater than $y$. The two factors have disjoint prime supports, so $\mu(n)=\mu(a)\mu(m)$. Every label $a$ has the **same pool of admissible cofactors**. This condition lets us reuse a cofactor on the two sides of a pair. For the test we used integer $y\le\sqrt X$.

Set $A=\lceil\sqrt X\rceil$. Sort the squarefree labels $A\le a\le X$. Read the list from the left. If two consecutive available labels $a<b$ have opposite signs, pair them and advance past both. Otherwise leave the first one unmatched and advance by one. For every admissible $m$ for which both $am$ and $bm$ land in the band, the two contributions cancel exactly.

**Endpoint packing.** The label intervals $[a,b)$ are disjoint. For fixed $m>0$, a band containing exactly one of $am,bm$ must have an endpoint $T\in\{\lfloor X/2\rfloor,X\}$ with $am\le T<bm$. Equivalently, $[a,b)$ contains $\lfloor T/m\rfloor$. At most one pair crosses each endpoint for each $m$, and the crossing requires $m\le T/A$. Therefore

$$
\#\{\text{single surviving partners}\}\le
\left\lfloor X/A\right\rfloor+
\left\lfloor\lfloor X/2\rfloor/A\right\rfloor\le \tfrac32\sqrt X .
$$

Each surviving partner weighs $+1$ or $-1$. This bounds their accumulated **signed** contribution at every cutoff, for every choice of $y$, even if $y$ changes with $X$. The Lean theorem proves the sharper integer count for arbitrary disjoint label intervals and finite cofactor pools. The smooth-factor selection and the application to signed weights above are written deductions. [Packing theorem](LargePairBoundary.lean) · [Implementation and independent integer sieve](large_atom_pairs.py)

### What survived at the 2,739 peak

At $X=73,791,943$ the integer ceiling of the square root is 8,591 and the endpoint budget is 12,883. The scan below uses the original band coprime to **six**. A second calculation factored every number in the band in segments and independently checked the signed total for small labels and for large labels at each of the three prime cutoffs.

| Largest allowed prime of the label $y$ | Interior pairs canceled | Surviving endpoint terms | Endpoint signed sum | Unpaired large labels, signed | All small labels, signed |
|---:|---:|---:|---:|---:|---:|
| 31 | 5,543 | 369 | −9 | −9,073 | +6,343 |
| 47 | 20,402 | 308 | +20 | −1,433 | −1,326 |
| 97 | 62,710 | 264 | +46 | +102,362 | −105,147 |

The last three columns in every row sum to −2,739. Choosing $y=97$ cancels the most interior pairs of these trials. It also leaves the two largest opposite-signed remainders. At the excursion's opening and closure the corresponding triples are $(48,100273,-100321)$ and $(41,104073,-104114)$. At those two checkpoints the small-label column was recovered from the earlier exact band total of zero. At the peak it was checked directly.

### The first missing estimate

Write $U_y(X)$ for the signed contribution of unpaired large labels and $L_y(X)$ for the signed contribution of all labels below $A$. It suffices to prove that, for a specified choice $y=y(X)$,
$$
|U_y(X)+L_y(X)|\le C_\varepsilon X^{1/2+\varepsilon}
\quad\text{for all sufficiently large }X.
$$
The endpoint theorem shows this is also necessary up to its constant. The $y=97$ row shows how much is lost by taking the two absolute values individually. The pairing supplies no estimate for their signed sum.

## Which other atoms cancel

The table covers the relevant mechanisms identified in the kernel and the cited project studies. An atom can appear in more than one row because the observable changes.

| Atom or operation | Exact cancellation mechanism | What the denominator cutoff leaves |
|---|---|---|
| Prime edge $r,pr$ | If $p\nmid r$, the two Möbius signs are opposite. Multiples of $p^2$ have zero weight. | A ratio-two band can contain at most one endpoint of any proper divisibility edge. Peeling the prime yields the difference of the same filtered sum at $X$ and $X/p$. |
| Semiprime diamond, including $6,15$ and balanced semiprimes | For two fresh primes, the signs at $r,pr,qr,pqr$ are $\mu(r)(+,-,-,+)$. The full face sums to zero. | Only the two middle vertices can coexist in the actual band, and they **reinforce**. For example both 5 and 7 contribute −1 at $X=8$. The atoms 6 and 15 illustrate the lattice rule but are themselves excluded by the band’s mask. |
| Higher Boolean shells, including $30,1001,30030$ | For a squarefree top $D>1$, inclusion–exclusion gives $\sum_{d\mid D}\mu(d)=0$. The complement $d\mapsto D/d$ reverses sign precisely when the number of primes of $D$ is odd. In particular 30 and 1001 have odd rank, whereas 30030 has even rank. | The complement takes $(X/2,X]$ to $D/X,2D/X)$. In log coordinates its reflection center is exactly $\tfrac12\log D$. Equal geometric distance from the square-root center has no universal sign implication. |
| Repeated prime powers, mixed-exponent, highly composite, and factorial shells | On a prime-power chain the unweighted Möbius column is $1,-1,0,\ldots$. Inversion sums it to zero on a full nontrivial chain. Tensoring the chains leaves just the squarefree divisor cube in a full divisor sum. | A nonsquarefree denominator has zero Möbius weight; its individual squarefree divisors can still contribute at different cutoffs. In the phase lift the same exponent $e$ gives $z_p^{e-1}(z_p-1)$, retaining multiplicity information in another observable. |
| Crystal strings and ranks | Raising/lowering operators annihilate the spin-zero combination $\lvert2\rangle-\lvert3\rangle$ in $\operatorname{Div}(6)$. A full cube also balances its total even and odd ranks. | A divisibility chain meets this dyadic band at most once. Within one squarefree rank every Möbius sign agrees. In the peak band coprime to 30, ranks 1 through 6 contribute −2,072,132, +4,059,943, −2,554,320, +611,154, −47,748, +584. These total −2,519 before the 5-switch supplies the remaining −220. |
| Incomparable supports on opposite ranks | $77m$ and $73m$ carry opposite signs when $m$ is squarefree and coprime to $30\cdot77\cdot73$. Both can occur at one cutoff. Large smooth labels above use the same principle with a common rough cofactor. | At the peak in the prime-to-30 band this fixed pair cancels 90,777 interiors, with endpoint weight −3 and unmatched weight −2,516. The unmatched set is the complement of the two admissible product families. It includes some multiples whose cofactors fail the condition. |
| Clipped weighted diamonds | A constant weight on all four corners has zero mixed difference. More generally, flatness along an axis causes exact cancellation. | For the reviewed shell window, $622\le a,\ j\ge1$, no ×5 edge has both ends occupied. Combining the two ×3 differences across the ×5 direction saves zero additional unsigned mass. This is a different window and weight than the 2,739 band. |
| Roots of unity, apex and Ramanujan modes | Equal phasors around a full regular polygon sum to zero; a primitive denominator orbit has first Fourier sum $c_q(1)=\mu(q)$. A full mode average kills off-diagonal characters by orthogonality. | The reduced-address sum returns exactly the signed Möbius value at that denominator. The across-denominator surplus survives. A zero apex harmonic or a zero crystal vector does not force a zero dyadic band. |
| Farey reflection and paired rank offsets | Reflection cancels suitable odd cross terms in the squared rank-displacement expansion. | Squared offsets of the retained cluster means remain. Ford tangency can connect equal Möbius signs, as it does for $2/5,3/7$. |
| Weighted divisor and conductor atoms | The coefficient $\beta(n)=\sum_{d\mid n}\mu(d)/(n/d)=\prod_{p\mid n}(1-p)/n$ has exact internal cancellations, including at prime powers. Phase averaging splits energy into conductor squares. | The arithmetic coefficient usually survives: $\beta(6)=1/3$. Signs can reinforce across successive conductor steps. The constant conductor retains $S(X)^2$. |
| All prime directions together | On squarefree $n$, $\log n=\sum_{p\mid n}\log p$ allocates its signed weight to all its prime directions. The prime and composite layers have opposite net signs at the peak. | In the prime-to-30 band, the reported weighted totals are about −36.900 million and +36.855 million. The logarithmic decomposition is exact; those decimal evaluations are numerical. Removing the log weight uniformly would require a signed estimate across cutoffs. |

[Locked FVLT kernel, crystal and atlas sections · Semiprime atom example · Conductor cross terms · Farey reflection · Gemini’s rank, pairing, and weighted prime tables · Clipped-window review

Additional mechanisms in the atlas include the following.

- In the centered three-tooth Vernier, reflection pairs the center row to zero for each odd denominator greater than one. Each flank still reads the Möbius sign, so the two flanks together retain twice the signed band. The Dirac/Fock matching formulation isolates the number of unmatched signed states. It requires a quantitative rank or matching estimate. Three-tooth and Dirac results
- The Seifert flanks at five split into a symmetric line and a line carrying $\chi_5$. This detects a local character switch. The ordinary denominator band still requires a signed estimate over many shells. Seifert flank calculation
- Wilson's polygon pairs each unit with its multiplicative inverse. For an odd prime the two fixed vertices give product $-1$. This multiplicative pairing concerns one fixed modulus. It does not assign opposite Möbius signs to neighbouring denominators. [Wilson polygon](https://github.com/hypatiaa/factorial-oracle/blob/42b9a47e99ff9d88f7a219f44994d01258ff5eb4/WILSON.md)
- The diagonal Möbius phase lift vanishes at alignment to the exact order given by the number of distinct prime directions. Stepanov's degree count controls such zeros. A bound on the mass of the large values would still be needed for the energy observable. Diagonal lift

- García's inverse-address phases extend the numerator sum to Kloosterman observables. Setting the coefficient of the inverse to zero and the numerator coefficient to one recovers the Ramanujan row $c_q(1)=\mu(q)$. Consequently a bound for a complete sum at one fixed denominator leaves the running sum over denominators to estimate.
- Eisenstein rotations and the order-nine section average move character modes while preserving the constant energy mode. On the recorded field of order 19 the equal order-nine mixture has the reported sign through all 18 nonzero labels. A sign theorem uniform over fields and cutoffs is a separate step. Rotation study

## The two transcendental frequencies

Weight an opposite-sign pair $am,bm$ by the Mellin phase $n^{it}=\exp(it\log n)$. Up to its common sign and a unit phase, its residual magnitude is $2|\sin(\tfrac12t\log(b/a))|$. At zero time it cancels exactly. Away from zero time its oscillation measures the logarithmic distance between the two labels.

Take $u=77/73$ and $v=143/139$. Both $\log u$ and $\log v$ are transcendental by the Hermite–Lindemann theorem. More is true: their **ratio** is transcendental. A rational ratio would give $u^k=v^l$ with nonzero integer exponents, contradicted by the 73-adic valuation. An algebraic irrational ratio would give an algebraic value $u=v^{\log u/\log v}$, contradicting Gelfond–Schneider. Consequently the two pairs have no common exact return at a nonzero real time. This establishes incommensurable rotation rates. It supplies neither a bound on near-returns nor an upper bound on the unmatched Möbius mass at time zero. This paragraph is a written application of classical transcendence theorems. [Baker, Theorem 1 and its corollaries](https://www.maths.ed.ac.uk/~jmf/MaOv/fieldsmedals.pdf#page=170)

### Continued fractions give simultaneous near-returns

For the separate Mellin rotation, let $\alpha=\log(77/73)/\log(143/139)$. The beginning of its continued fraction is $[1;1,7,2,1,4,3,12,1,\ldots]$. At time $t=2\pi k/\log(143/139)$ the second pair is exactly aligned. If $h/k$ is a convergent to $\alpha$, the residual chord of the first pair is bounded by $2\pi|k\alpha-h|$.

| Convergent $h/k$ | Certified upper bound for the first pair's chord |
|---|---:|
| $220/117$ | 0.016312304 |
| $707/376$ | 0.001301609 |
| $8704/4629$ | 0.000693005 |

The code encloses each logarithm by summing the rational series for $2\operatorname{atanh}((n-d)/(n+d))$ with a rigorous tail. It checks that both interval endpoints produce the same stated continued-fraction digits and rounds each chord bound upwards. This certifies near-returns for the two Mellin frequencies. The normalized common-order gearbox above gives exact agreement for different denominators at *every* spin. These are two distinct tests. [Exact continued-fraction computation](phase_returns.py)

## Verification

The local Lean 4.35.0 runs used Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The three axiom audits cover 95 distinct theorems, all using only a subset of `propext`, `Classical.choice`, and `Quot.sound`. The continued fractions, the excursion counts, and the classical transcendence deductions have the separate evidence described above.

## Reproduction

Run `python replay.py` from this folder, or pass a dependency-ordered list of modules. The harness compiles in a fresh directory, audits exported theorem axioms and invokes the pinned Lean checker's own replay-from-imports routine directly on the named modules. It reads the three existing project sources from their original directories. Use `python large_atom_pairs.py` for the signed integer check (NumPy required) and `python phase_returns.py` for the rational phase bounds. [Band replay](REPLAY.txt) · [Oracle replay](ORACLE_REPLAY.txt)
