# Congruent numbers and our RZ1 curve

19 December 2026 · [Rank paper, §16.4, Corollary 16.7, p. 891](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf#page=891) · [Source at the pinned revision](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex#L62069-L62119) · [Our RZ1 descent](DESCENT.md)

**Is a positive integer $n$ the area of a rational right triangle?** Scale all sides by $d$ and the area scales by $d^2$. So it suffices to test the squarefree part of $n$. The elliptic curve is $E_n:y^2=x^3-n^2x$. Our rank-zero benchmark is $E_1$. The whole family consists of quadratic twists of that curve.

## What generalizes from RZ1

For a rational point $(x,y)$ with $y\ne0$, set $X=x(2P)$. The three square identities behind our descent become

$$
X=\left(\frac{x^2+n^2}{2y}\right)^2,\qquad
X\pm n=\left(\frac{x^2\pm 2nx-n^2}{2y}\right)^2.
$$

The common difference of the three squares is the target area. The identities extend to every $n$. The contradiction in our Fermat descent is specific to the square class of 1. For $n=6$, the point $(12,36)$ gives $X=25/4$, hence the squares $1/4,25/4,49/4$. Taking the sum and difference of the outer square roots as legs, and twice the middle root as hypotenuse, gives the 3–4–5 triangle.

The rational torsion of $E_n$ consists of the point at infinity and $(0,0),(\pm n,0)$. The paper gives a reduction argument on p. 891. Thus a rational point with $y\ne0$ is equivalent to positive rank. Only the implication from central vanishing to positive rank is needed to complete the classical test. No leading coefficient or Sha order enters.

## A signed count

For squarefree $n$ choose $(m,t)=(n,2)$ for odd $n$ and $(n/2,4)$ for even $n$. Let $R_u$ count **all signed integer triples** satisfying $x^2+ty^2+uz^2=m$. In $R_8$ the even-$z$ count is $R_{32}$ by substitution. The odd-$z$ count is $R_8-R_{32}$. The coefficient of $q^m$ in

$$
q\prod_{j\ge1}(1-q^{8j})(1-q^{16j})\sum_{y\in\mathbb Z}q^{t y^2}
$$

is $C=R_{32}-R_8/2$, exactly half the signed difference. [Tunnell’s theorem](https://doi.org/10.1007/BF01389327) relates $C=0$ to $L(E_n,1)=0$. A nonzero coefficient already excludes a rational triangle. For sufficiency, the December authors invoke their Theorem 1.3 with one vanishing coefficient. This comparison does not independently verify that proof or a separate Lean formalization of the corollary.

| $n$ | $m$ | $t$ | even $z$ | odd $z$ | $C$ | Independent interpretation |
|---:|---:|---:|---:|---:|---:|---|
| 1 | 1 | 2 | 2 | 0 | 1 | RZ1 descent excludes area 1 |
| 5 | 5 | 2 | 0 | 0 | 0 | Triangle with legs 3/2 and 20/3 |
| 6 | 3 | 4 | 0 | 0 | 0 | Triangle with legs 3 and 4 |
| 17 | 17 | 2 | 4 | 12 | −4 | Excluded by necessity |
| 34 | 17 | 4 | 4 | 4 | 0 | Triangle with legs 17/6 and 24 |
| 41 | 41 | 2 | 16 | 16 | 0 | Triangle with legs 123/20 and 40/3 |

**17 and 34 isolate the effect of changing one weight.** The exponent $m=17$ stays fixed. With $t=2$, the absolute triples are $(3,2,0),(3,0,1),(1,2,1)$, contributing $4,4,8$ signed solutions. With $t=4$, they are $(1,2,0),(3,0,1)$, contributing $4,4$. The two parity contributions cancel for 34.

There are two ways the coefficient can vanish. For squarefree $n\equiv5,6,7\pmod8$ both counts vanish by the possible square residues modulo 8. For example, with even $n\equiv6$, $m\equiv3\pmod4$ whereas $x^2+4y^2+8z^2$ is 0 or 1 modulo 4. For odd $n$, odd $x$ forces $x^2+2y^2+8z^2$ to be 1 or 3 modulo 8. In examples such as 34 and 41 both counts of even and odd $z$ are positive. Neither form of vanishing gives the exact rank or supplies side lengths.

## Exact finite check

[Run script](check.py) with Python 3 using the standard library. [Results](counts.csv) · [Summary](summary.json). Fraction columns are exact rational strings.

* Enumerated the signed representations for all 6,083 squarefree integers through 10,000. Separately multiplied the truncated Euler products and the theta series through that degree. Every coefficient agreed.
* 2,580 coefficients were nonzero. Of the 3,503 zero coefficients, 3,050 had no representations and 453 had equal positive parity counts.
* Independently enumerated primitive Pythagorean triples with Euclid parameters $1\le v<u\le300$, removed the square factor of each area, and retained one triangle per squarefree area within the range. This produced 396 witnesses. All passed the count criterion. Each was checked by exact area, Pythagoras, conversion to the curve and back, and the two shifted-square identities.
* The 3,107 remaining zero coefficients have no witness in this bounded search. The search says nothing against them. The paper’s claimed converse would cover them all. The labels in the CSV keep this distinction explicit.
