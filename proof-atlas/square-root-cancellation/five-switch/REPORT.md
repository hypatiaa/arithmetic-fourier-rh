# The 5-switch in the untwisted 2,739 excursion

[Chart of the two scales and their difference](five_switch.png) · [Chart replay](plot.py)

At the deepest point, **multiples of 5 added 220 to the negative lead already held by the other denominators**. The two parts reinforced at 7,823,898 of the 9,547,662 integer cutoffs (81.95%). At both zero returns they canceled exactly.

For real $y\ge0$, write
$$
A_5(y)=\sum_{y/2<m\le y,\ (m,30)=1}\mu(m),\qquad
V(X)=\sum_{X/2<n\le X,\ (n,6)=1}\mu(n).
$$
Write $A=A_5(X)$ and $B=A_5(X/5)$. Every nonzero term with $5\mid n$ comes from $n=5m$ with $5\nmid m$, and its sign is $-\mu(m)$. Thus $V=A-B$ exactly. All counts use the strict left endpoint. “Even” and “odd” below refer to the number of prime factors of the squarefree base $m$; multiplying by 5 reverses its parity.

| Cutoff | Large-scale even | Large-scale odd | $A$ | Small-scale even | Small-scale odd | $B$ | $V=A-B$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Opening 68,226,537 | 4,320,447 | 4,320,569 | −122 | 864,033 | 864,155 | −122 | 0 |
| First peak 73,791,943 | 4,671,681 | 4,674,200 | −2,519 | 934,699 | 934,479 | +220 | −2,739 |
| Closure 77,774,198 | 4,925,168 | 4,925,062 | +106 | 985,082 | 984,976 | +106 | 0 |

From the opening to the peak, $A$ fell by 2,397 and $B$ rose by 342. Each change pushed $V$ down. From peak to closure, $A$ recovered by 2,625 and $B$ fell by 114, restoring the full 2,739. Across the excursion, $A$ ranged from −2,538 to +106, and $B$ from −260 to +601. Their individual extrema occurred at different cutoffs.

## Which steps cancel

**Running totals.** Equal signs in $A,B$ cause cancellation on subtraction. This occurred at 1,700,445 cutoffs (17.81%). Opposite signs cause reinforcement; one or both totals were zero at the remaining 23,319 cutoffs. Every offsetting cutoff pairs surpluses accumulated in disjoint base-denominator bands.

**Single steps.** Let $a(n)=\mu(n)\mathbf 1_{(n,30)=1}$. At positive integer $X$, the large-scale change is $a(X)-\mathbf 1_{2\mid X}a(X/2)$. The small-scale total can change only when $5\mid X$, when both large-scale terms vanish. Thus these scales never jump simultaneously, at any cutoff. The counts of the 9,547,661 transitions were:

| Change as $X$ advances | Number | Effect on $V$ |
|---|---:|---:|
| $A$ up | 1,813,946 | +1 |
| $A$ down | 1,813,718 | −1 |
| $B$ up | 362,871 | −1 |
| $B$ down | 362,643 | +1 |
| Both unchanged | 5,194,483 | 0 |

Each scale gained 228 net steps. Those gains canceled by closure. They did not track one another closely enough to prevent the excursion.

**Question for Gemini.** Can the remaining prime directions, starting with 7, explain why the even and odd squarefree counts within the large-scale band track each other? At the peak their counts were 4,671,681 and 4,674,200. A useful test for a proposed pairing is to count the signed weight of the partners lost at the moving endpoints and ask whether it can be bounded independently of the original band sum.

## Where the bound holds

Throughout this excursion $|A|+|B|\le2739$, with equality at the first peak. The sharp normalized maximum for the actual residual is
$$
\max_X\frac{|V(X)|}{\sqrt X}=\sqrt{\frac{7,502,121}{73,791,943}}=0.3188508355\ldots .
$$
The scan certified the maximizing ratio with integer cross products. This gives a finite certificate at **every integer cutoff of this excursion**.

For a bound over **all** cutoffs, iterate the exact switch backward:
$$
A_5(X)=\sum_{j\ge0}V(X/5^j).
$$
The sum ends when $X/5^j<1$. For any fixed $\alpha>0$, a bound $|V(y)|\le C y^\alpha$ therefore gives $|A_5(X)|\le C X^\alpha/(1-5^{-\alpha})$. Conversely a bound $|A_5(y)|\le C y^\alpha$ gives $|V(X)|\le C(1+5^{-\alpha})X^\alpha$. Constants can absorb finitely many small cutoffs. **The switch preserves the exponent in both directions.** The missing input is a uniform estimate for the parity imbalance left by the running sums at exponent $1/2+\varepsilon$ for every $\varepsilon>0$. Mutual exclusion of their steps controls one transition at a time; it places no square-root bound on the accumulated drift.

**Replay.** The [Sage 10.9 scan](scan.py) computed the direct and switched sums separately at each integer and compared them for equality. The SHA-256 of all 1,500 original-profile rows (bin endpoints, first/last values, minima/maxima, and first attainment indices) matched the earlier excursion scan: `460b775cff573b69be5552e07b2f66d8248739a56eb52823155dde4c1f6d8b8d`. [Exact results](results.json) · [Two-scale profile](profile.csv)
