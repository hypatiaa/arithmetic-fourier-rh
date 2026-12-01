# What the gearbox and square-shell bridges measure

1 December 2026. These are written deductions and exact integer or rational checks. The existing Lean sources are linked at the steps they establish. Run the [checker](check.py) with Python and NumPy to reproduce the tables.

## Choosing a spin selects whole oracle orders

Write $c(n)=\mu(n)1_{(n,6)=1}$ and $V(X)=\sum_{X/2<n\le X}c(n)$. For a squarefree contributing denominator set $a=(n,y!)$ and $m=n/a$. Let $H_m$ be the sum of the actual signed weights of order $m$. Their sum is $V(X)$. In the unit-amplitude gearbox the two teeth have phases $e^{\pi i s t_1} e^{\pm\pi i s/m}$. [Lean identification](GearboxPair.lean#L26)

All occupied orders are odd. Take the carrier $t_1=1$ and set the free spin to $s=r/2$ with $r$ positive and odd. Then the carrier is purely imaginary. The imaginary part of the sum of the two teeth vanishes exactly when the whole pair sums to zero. This happens when $\cos(\pi r/(2m))=0$, equivalently $m\mid r$. This specializes the spread branch of the kernel's ALG-5. It uses the individual pair before mixing orders.

Reading the zero indicator for each pair with its actual signed weight gives $G(r)=\sum_{m\mid r}H_m$. On the divisors of the odd host $L=\operatorname{lcm}\{m:H_m\ne0\}$, Möbius inversion recovers each $H_m$ from $G$. That is an exact order readout. At $s=L/2$ every occupied pair sums to zero for every choice of weights. The observable at spin zero is still $V(X)$ on either tooth.

At $X=35,y=5$, order 7 has weight $+1$ from denominator 35. Orders 19, 23, 29 and 31 each have weight $-1$. At $s=7/2$ precisely the pair for denominator 35 closes. At $s=2750041/2$ they all close. The band surplus is $-3$ in this example.

## The Ramanujan projection retains the origin

Remove the common carrier and sample the positive tooth at $s=2j$. On the odd host this gives $F(j)=\sum_m H_m e^{2\pi i j/m}$. Averaging $F(uj)$ over the units $u\bmod L$ yields
$$
 PF(j)=\sum_m H_m c_m(j)/\varphi(m),\qquad PF(0)=V(X).
$$
Here $c_m(j)$ is the Ramanujan sum. Each unit class mod $m\mid L$ occurs equally often on reduction. Orthogonality of the distinct primitive additive characters gives $\frac1L\sum_j|PF(j)|^2=\sum_m H_m^2/\varphi(m)$. In the fixture above the checker sums over the divisor classes with their exact sizes and obtains $4667/13860$.

Recovering the origin by weighted Cauchy gives the product of this energy with $\sum_{H_m\ne0}\varphi(m)$ as an upper bound for $|V(X)|^2$. That product is already at least $(\sum_m|H_m|)^2$. Every prime $p>y$ in the upper half-band has its own weight $-1$, so this step loses the cross-order cancellation we need. This uses the weighted superclass bridge in kernel II.3c. The [B1 exact-conductor theorem](https://github.com/hypatiaa/FVLT/blob/7fa8e1984b46d5628b37a75a29dc8b12ae323798/Lean/projects/conductor-energy-bridge/ConductorBridge.lean#L10) has a separately defined comb.

## Averaging adjacent cutoffs exposes the interior contribution

For $k\ge1$, the one-step difference of $V$ is $c(k)$ for odd $k$ and $-c(k/2)$ for even $k$. At an even upper endpoint $c(k)=0$, and its half exits the band. Thus the speed is at most one. Put $S=B^2$, $U=(B+1)^2$, $w=2B+1$, and let $\bar V_B=w^{-1}\sum_{t=S}^{U-1}V(t)$. The average distance from any one cutoff to all the others is at most $B$, its value at an endpoint. Consequently
$$
 |V(t)-\bar V_B|\le B,\qquad S\le t<U .
$$
The uniform estimate $V(X)=O_\epsilon(X^{1/2+\epsilon})$ is therefore equivalent to $\bar V_B=O_\epsilon(B^{1+2\epsilon})$ for every $\epsilon>0$. This applies the method of the [square-shell bridge](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/79122516f0a066c0d55196600ce1d54f234e9e44/proof-atlas/evidence/hard-pair-bridge/ShellRamp.lean#L86) to $V$. The existing Lean file treats its own quadratic form. The [crystal bridge](https://github.com/hypatiaa/FVLT/blob/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/farey-character-bridge/CrystalBridge.lean#L283) already recovers $M(x)=V(x)-V(x/3)$.

For the direct arithmetic check, take $h(n)=\max(0,U-\max(n,S))$. Exchanging the finite sums gives
$$
 w\bar V_B=\sum_n c(n)\,[h(n)-h(2n)] .
$$
The coefficient is exactly $w$ for $\lceil U/2\rceil\le n\le S$. These denominators are present at every cutoff. Only the two edges receive fractional weight after division by $w$. Their combined support has size $O(B)$, so their signed mean already satisfies the square-root budget by counting. A uniform square-root estimate for the common interior is the first missing bound on this route.

| $B$ | Range of $V$ on shell | Exact mean | Common interior | Mean from the two edges |
|---:|---:|---:|---:|---:|
| 3 | −3 to −1 | −2 | 0 | −2 |
| 10 | −9 to −4 | −47/7 | −3 | −26/7 |
| 100 | −27 to −17 | −1496/67 | −26 | 246/67 |
| 1,000 | 62 to 100 | 160391/2001 | 109 | −57718/2001 |
| 8,590 | −2,739 to −2,560 | −15145829/5727 | −2,673 | 162442/5727 |

On the peak shell the prime contribution to the mean has numerator $-35,603,048,828$ and the remaining terms contribute $+35,557,611,341$, both over $17,181$. The checker reconstructs each cutoff by its entry and exit step, compares their sum with the independent ramp calculation, and checks the value at $73,791,943$.

## Other algorithms and bridges reviewed

- ALG-1 tests a single tooth for divisibility. ALG-2 resolves phase orders and gcd classes. ALG-3 recovers ratios on comparable divisors from unwrapped windings. They identify labels and candidate pairs. Their statements give no estimate on the signed total of different labels.
- The positional bridge in V.8 gives the atomic edges from 1 to 7, 11 and 13 in the 1001 lattice, with positions in the 720 lattice. None of those edges has both endpoints in a common upper half-band even after a common dilation. The separate totient bridge in V.9 sends each nontrivial $c\mid1001$ to the even denominator $\varphi(c)$, excluded by the coprimality-to-six condition. ALG-4 reserves the open phasor reconstruction problem for the positional bridge.
- The [Dirac pairing bridge](https://github.com/hypatiaa/FVLT/blob/ba94084eafa8c22e693f4ae8160190d0c04e2ee6/Lean/projects/farey-character-bridge/VernierPairingDirac.lean#L553) produces null vectors from equal columns. The missing independent rank bound remains essential. The Hilbert and Fock-space material suggests representations, while the weighted Ramanujan calculation above tests the specific norm on this observable.

The strongest reduction here is the square-shell comparison. It bounds the motion between cutoffs and the whole boundary contribution. Controlling the signed interior still requires arithmetic cancellation between orders.
