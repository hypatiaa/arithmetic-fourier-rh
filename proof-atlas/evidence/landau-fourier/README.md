# Which arithmetic information survives a Fourier transformation?

[Interactive examples](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/landau-fourier/) · [RH Proof Atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/) · [Minimal atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/liu-minimal/) · [Gaussian twists of 17 and 34](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/main/proof-atlas/evidence/bsd-hecke/README.md)

At the very primes that can divide $n^2+1$ (apart from 2), the quadratic Farey projection vanishes identically. The Fourier pen still measures the twisted Mertens sum. The common switch is the sign of the quadratic character at $-1$. Here is how to check it, together with two other comparisons covering [Landau's four problems](https://www.numdam.org/articles/10.5802/jtnb.676/).

## From graph search to an arithmetic test

A keyword search over 3,911 mathematical records in one ArcadeDB graph produced overlapping sets of candidates. Farey and character terms occurred together in 16 records, Farey and inversion weights in 7, characters and spectral terms in 49, reflection or pairs and spectral terms in 53, and primes and pairs in 89. These are retrieval counts. The choice of operations and target sequences was guided by the mathematics. The public replay starts at the arithmetic tests. It needs no database.

The motivating [17 to 34 transformation](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/main/proof-atlas/evidence/bsd-hecke/README.md) changes a coefficient by a known character. Try instead to **find** the signs of a linear functional that maps one finite sequence to another. The atlas already contains the modulus-7 case and the general character formula. That makes them controls for the search.

### Recovering signs

Write $R_N(x)$ for the count of positive reduced fractions at most $x$ with denominator at most $N$, for $0\le x\le1$. Include the right endpoint. For an odd prime $p$, put $\chi(a)=(a/p)$, the Legendre symbol. Define

$$D_a=R_N(a/p)-R_N(1)a/p,\qquad M(t)=\sum_{d\le t}\mu(d),\qquad W_p(N)=\sum_{k\le N}\chi(k)M(\lfloor N/k\rfloor).$$

Enumerate every sign vector on $1,\ldots,p-1$ with first entry $+1$. Require $\sum w_aD_a=gW_p(N)$ for a fixed nonzero $g$. Order 1 determines $g$, since $W_p(1)=1$. Fit through order 16 and check orders 17 through 256 separately. The two sides use direct fraction enumeration and a divisor recursion respectively.

| p | Masks | Surviving masks in residue order | Failures on 240 further orders |
|---|---:|---|---:|
| 7 | 32 | ++−+−− | 0 |
| 11 | 512 | +−+++−−−+− | 0 |
| 13 | 2,048 | none | — |

Uniqueness here is within this finite family. At 13, 62 masks already have zero gain at order 1. Neither a general impossibility for other transforms nor a blind discovery follows.

### Why the multiplier changes

Counting reduced fractions by Möbius inversion and grouping by the remaining denominator gives $R_N(x)=\sum_{k\le N} M(\lfloor N/k\rfloor)\lfloor kx\rfloor$. Subtract the linear term to get

$$D_a=-\sum_{k\le N}M(\lfloor N/k\rfloor)\{ak/p\}.$$

When $p\mid k$ the fractional part vanishes. Otherwise multiplication by $k$ permutes the nonzero residues. Since $\chi(k)^{-1}=\chi(k)$ this gives the unnormalized identity

$$A_p(N)=\sum_{a=1}^{p-1}\chi(a)D_a=g_p W_p(N),\qquad g_p=-\frac1p\sum_{a=1}^{p-1}a\chi(a).$$

Compare the atlas sources for [inversion](https://github.com/hypatiaa/FVLT/blob/f8cd3e145784e48b45023948ab2d2ff9735737a7/Lean/projects/farey-orbit-contrast/FareyRankInversion.lean#L54), the [normalized coefficient](https://github.com/hypatiaa/FVLT/blob/fd9bf7bff0f2ec6a7633be0a566b53aba123b4c6/Lean/projects/farey-prime-character-energy/FareyPrimeCharacterFormula.lean#L70), and [parity](https://github.com/hypatiaa/FVLT/blob/fd9bf7bff0f2ec6a7633be0a566b53aba123b4c6/Lean/projects/farey-prime-character-energy/FareyPrimeCharacterParity.lean#L52). For the normalized character coefficient divide both the projection and its multiplier by $p-1$.

* If $\chi(-1)=+1$, pairing $a$ and $p-a$ and using $\sum\chi(a)=0$ gives $g_p=0$.
* If $\chi(-1)=-1$ and $p>3$, Dirichlet's class-number formula gives $g_p=h(-p)$, the class number of the imaginary quadratic field of discriminant $-p$. See [McLeman and Rasmussen, introduction](https://arxiv.org/pdf/1008.4766#page=1). For $p=3$ direct summation gives $1/3$. The replay also enumerates reduced forms for the applicable primes through 97.

### Change what the pen reads

With the instrument's positive phase $e^{\pi i s}$, take $s=2ak/p$ and write $\zeta=e^{2\pi i/p}$. Use the weights **before** the Farey projection.

$$Z_a=\sum_{k\le N}M(\lfloor N/k\rfloor)\zeta^{ak},\qquad \tau_p=\sum_{a=1}^{p-1}\chi(a)\zeta^a,\qquad \sum_{a=1}^{p-1}\chi(a)Z_a=\tau_p W_p(N).$$

The same permutation proves this formula. For a multiple of $p$, use $\sum\chi(a)=0$. Orthogonality gives $|\tau_p|^2=p$, so division by $\tau_p$ is always available. At $N=40$ the triple $(g_p,W_p,A_p)$ is $(1,2,2)$ at 7, $(0,6,0)$ at 13, and $(3,-6,-18)$ at 23. The pen gives $6\tau_{13}$ at 13. The zero scalar $A_{13}$ alone cannot supply the lost information.

For all 6,144 prime and order combinations the test compares integer coefficients modulo $z^p-1$ before evaluating at $\zeta$. [Pen readings](pen.json) record the FVLT Gauss pen with $q=X=p$, $a=1$, and Legendre weights. Displayed complex endpoints are rounded. [Exact examples](projections.json) include $pD_a$, the polynomial coefficients, and reduced forms.

## Two pairs of Landau questions

Let $f$ be the indicator of primes through 65,535, extended by zero. The finite tests below use the **same** 6,542 primes.

### Goldbach and twin primes

Write $F$ for the positive Fourier transform of $f$ padded to length 131,072. Reflect the second input to turn sums into gaps.

$$G(h)=\sum_x f(x)f(h-x),\qquad T(h)=\sum_x f(x)f(x+h),\qquad \widehat G(k)=F(k)^2,\quad \widehat T(k)=F(k)F(-k).$$

Over the complex numbers the spectra have equal magnitudes. Where $F(k)\ne0$, the multiplier taking the gap spectrum to the sum spectrum is $F(k)/\overline{F(k)}$. Magnitude alone discards that phase. For the periodic coprime indicator $U_W$ of a squarefree wheel, reflection fixes the input. In each prime component exclude 0 and the target residue, which coincide when $p\mid h$. The Chinese remainder theorem gives both cyclic counts as

$$\prod_{p\mid W}(p-2+\mathbf1_{p\mid h}).$$

For even $W,h$, dividing by $\prod_{p\mid W,\ p>2}(p-2)$ gives the truncated normalized Goldbach local factor of FVLT §II.23.5e. The test checks every residue for wheels 6, 30, 210, and 2,310. On the actual prime sample $G(4)=1$ while $T(4)=860$.

* **Goldbach** needs $G(h)>0$ for every even $h\ge4$ using primes up to $h$. All 32,766 even targets through 65,534 pass.
* **Twin primes** needs the count at fixed gap 2 to grow without bound as the cutoff increases. There are 860 pairs with both primes through 65,535. The last starts at 65,519.

These are different quantifiers. Equal local factors do not control the global phase or furnish either estimate.

### Legendre and primes of the form n² + 1

Set $x_j=f(n^2+1+j)$ for $0\le j<2n$ with the cutoff high enough to cover the row. Pad with zeros to the next power of two $m$. With $Y$ its positive transform,

$$Y(0)=\sum_j x_j,\qquad \frac1m\sum_{k=0}^{m-1} Y(k)=x_0=f(n^2+1).$$

Legendre asks for a nonempty row for **every** positive $n$. The quadratic conjecture asks for a prime at the **first** position for infinitely many $n$. Rows 2 and 3 each have two primes. The first positions are 5 and 10. All 255 tested rows are nonempty and 42 have a prime first entry.

Here $n^2+1=N_{\mathbb Q(i)/\mathbb Q}(n+i)$. For an odd prime $p$ the number of roots of $n^2+1=0\bmod p$ is $1+\chi_p(-1)$. Hence the split primes, exactly those with zero Farey multiplier, are the odd primes that can occur as divisors. For example $13\mid 8^2+1$ and $17=4^2+1$. A split prime need not itself have a representation with imaginary part 1. Trial division through $n$ suffices for a particular row because $n^2+1<(n+1)^2$.

The Farey neighbour identity $(ab+cd)^2+1=(b^2+d^2)(a^2+c^2)$ when $|ad-bc|=1$ gives a second exact connection by expanding both sides. It supplies divisors rather than a lower bound for the number of prime values.

## What this establishes

These comparisons test shared coordinates in a graph. They do not establish a universal latent space, transfer a theorem between the four questions, prove RH or GRH, or add a Lean theorem. For instance the coefficients in $W_p$ have Dirichlet series $L(s,\chi_p)/\zeta(s)$ for $\Re s>1$ by absolute convergence and convolution. A finite change of coordinates gives no uniform cancellation estimate or control of zeros.

Run **python test.py** with Python 3.9+ and [pen.json](pen.json) alongside [the script](test.py). It rewrites [summary](results.json), [Farey](farey.csv), [projections](projections.json), [prime pairs](pairs.csv), and [square rows](squares.csv). Pair counts use a number theoretic transform modulo 998244353 with a checked root order. Padding avoids cyclic aliasing on the reported indices, and each count is bounded by 6,542, so the field residues determine integers uniquely. Direct sums check selected indices. The square tests use the same field. [File hashes](SHA256SUMS.txt) cover the public evidence package excluding the hash list itself.
