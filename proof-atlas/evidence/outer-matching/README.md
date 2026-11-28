# Divisibility matching on the residual outer half

At cutoff \(t\), the root \(r\) is odd and squarefree. After pairing with \(2r\) its remaining weight is \(w_t(r)=H_{\lfloor t/r\rfloor}-H_{\lfloor t/(2r)\rfloor}\). This is one throughout \(t/2<r\le t\). Write \(A_\pm\) for the outer counts and \(I_\pm\) for the inner remaining masses, using positive magnitudes. Spend each \(I_\mp\) on the opposite-sign outer roots in increasing order, with fractional payments allowed. Use this order on both signs. Results about surviving primes below apply to this ordering.

## Formalized finite identities

The [Lean module](OuterMatching.lean) proves the original harmonic Möbius sum equals the doubled odd-root sum, the positive and negative partition, and the exact unpaid balance of the successive-payment algorithm. It proves the three possible credits for \(3q\mapsto q\). Put \(D=A_+-I_-\), \(D'=A_--I_+\), \(A=A_++A_-\), and \(T=A+I_++I_-\). Then at every cutoff,
\[
D=A+(S_1-T)/2,\qquad (D-m)-(D'-m)=S_1 .
\]
Here \(m\) is the total outer-to-outer payment and the second identity holds for every \(m\). The theorem **shared_divisor_floor** takes a finite flow, its negative column budgets, and its allowed edges as arguments. It proves the positive residual is at least the number of full-credit isolated negative primes plus the signed row. All 20 exported theorems compiled with Lean 4.35.0, passed kernel replay, and passed the standard-axiom audit. [Replay log](REPLAY.txt)

## Outer exchanges

Direct divisibility is rigid. If two roots lie in \((t/2,t]\) and one divides the other, they coincide. To obtain a genuine opposite-sign edge, exchange divisors of a common multiple. Take squarefree \(d>1\) coprime to \(2\cdot3\cdot5\cdot7\cdot37\), with
\[
 t/42<d\le t/37,\qquad 35d\longleftrightarrow37d .
\]
The smaller endpoint exceeds \(5t/6\), the larger is at most \(t\), and both divide \(1295d\). They share \(d>1\). Their signs are \(\mu(d)\) and \(-\mu(d)\), so orient the payment from positive to negative. Same-side collisions force equal \(d\). A cross-collision forces \(37\mid d\), excluded by the coprimality condition. The Lean module checks the band, the signs, disjointness, and cancellation of the whole finite sum. For example, \(d=11,t=420\) pairs the positive root 407 with the negative root 385, both in the outer half.

For a rule defined at every cutoff, open these exchanges when the original outer prefix through \(\lfloor5t/6\rfloor\) on **each** sign has at least the opposite inner mass. Otherwise skip the exchanges. In the open case every proposed endpoint still has a full unit after the two prefix payments. The same endpoint guarantee holds if eligible \(3q\mapsto q\) payments took priority on both signs, since neither exchange endpoint is divisible by three. The prime-floor result below holds for the ordered inner payments, and also for that specific priority variant at sufficiently large cutoffs.

## Sage results on every cutoff in both windows

| Start | Cutoffs | Distinct exchanges at start | Range of exchange counts | Positive unpaid after exchanges, enclosing interval | Positive unpaid for **any** shared-divisor flow, lower bound |
|---:|---:|---:|---:|---:|---:|
| 6,494,029 | 2,548 | 4,511 | 4,510–4,514 | 229,415–229,494 | 69,623 |
| 246,928,484,461 | 496,918 | 171,457,562 | 171,457,561–171,457,906 | 8,711,568,659–8,712,348,558 | 1,573,351,724 |

SageMath 10.9 on Nucleus verified both prefix-budget inequalities separately at **every cutoff**. The treatment of high harmonic quotients gives outward rational bounds. The wheel counts, sign-prefix counts, and prime counts are integer computations. The final column uses at least 69,131 and 1,574,149,667 isolated primes respectively, plus a lower enclosure of the signed row computed from the same ledgers. Relabelling all roots positive removes every opposite-sign edge. [Window replay](outer_window.py) · [Run output](SAGE.txt)

## Unconditional bounds and their scope

1. **Positive outer deficit before the exchanges.** The odd squarefree count is \(4t/\pi^2+O(\sqrt t)\) by square-divisor inclusion–exclusion. Subtracting the count at \(t/2\) gives \(A=2t/\pi^2+O(\sqrt t)\). The unsigned harmonic sum over all squarefree indices is \(U=t+O(\sqrt t)\), by the same squarefree count under harmonic summation. Its odd part \(V\) satisfies \(V(t)+V(t/2)=U(t)\), whence \(V(t)=2t/3+O(\sqrt t)\) by iteration. Thus \(T=V(t)-V(t/2)=t/3+O(\sqrt t)\). The prime number theorem and \(S_1(t)=\sum_{k\le t}M(\lfloor t/k\rfloor)/k\) give \(S_1=o(t)\) by dominated convergence with majorant \(1/k^2\) after normalization. Hence \(D/t\to c=2/\pi^2-1/6\). The [analytic companion](OuterDensity.lean) proves **unconditional_deficit_density**, discharging all three normalized limits using the pinned García squarefree estimate, the quantitative natural Mertens theorem in Verified, dominated convergence, and the Basel sum. [Kernel replay](DENSITY_REPLAY.txt)
2. **Actual density paid by this family.** Each outer sign has prefix count on \((t/2,5t/6]\) asymptotic to \(2t/(3\pi^2)\). This follows by splitting the odd squarefree count by sign, using \(\sum_{r\le x,\,r\text{ odd}}\mu(r)=\sum_{j\ge0}M(\lfloor x/2^j\rfloor)=o(x)\). The inner mass of each sign is \((1/6-1/\pi^2)t+o(t)\), by the preceding identities and outer parity balance. The prefix coefficient is larger since \(\pi^2<10\). Thus the gate opens at every sufficiently large cutoff. The eligible \(d\) have density \(\delta=(6/\pi^2)\prod_{p\mid7770}p/(p+1)\), by square-divisor inclusion–exclusion in the coprime residue classes. The exchange count is \(\delta(1/37-1/42)t+O(\sqrt t)\). The unpaid positive mass has limiting ratio \(c-\delta(1/37-1/42)>0\). Even bounding the number of candidate integers by \((1/37-1/42)t+1\) already proves the linear obstruction for this family. Lean proves **exchange_floor** at every cutoff and **eventually_three_percent** for every subset of the candidate interval. The latter gives an unconditional strict lower bound of \(3t/100\) for all sufficiently large cutoffs.
3. **Every shared-divisor rule with this inner allocation.** A prime \(p\in(5t/6,t]\) survives with unit negative credit. Any other outer root sharing a divisor greater than one with \(p\) would have to be a distinct multiple of \(p\) at most \(t\), which is impossible. Once the prefix gate is open, for any such flow the positive unpaid mass is at least
\[
\pi(t)-\pi(5t/6)+S_1(t).
\]
The prime number theorem makes the first term asymptotic to \(t/(6\log t)\). The classical unconditional logarithmic saving \(M(x)\ll x/(\log x)^2\) gives \(S_1(t)=O(t/(\log t)^2)\): split its harmonic sum at \(k=\sqrt t\), use the logarithmic saving below the split and \(|M(u)|\le u\) above it. Consequently the positive unpaid mass is at least \((1/6-o(1))t/\log t\). This excludes a pointwise \(O_\varepsilon(t^{1/2+\varepsilon})\) bound for every \(\varepsilon>0\), and the corresponding window upper bound. The conclusion concerns this inner allocation followed by edges with a common divisor greater than one. Reallocating inner credit to large primes first, or permitting coprime edges, changes the problem. [Davenport's estimate at frequency zero](https://terrytao.wordpress.com/2021/07/05/quantitative-bounds-for-gowers-uniformity-of-the-mobius-and-von-mangoldt-functions/)

The sharper exchange-density coefficient in item 2 and the asymptotic deduction for all shared-divisor flows in item 3 are written deductions. The three-percent obstruction in item 2 and the finite prime-budget inequality in item 3 are kernel-replayed theorems. The Sage tests establish the displayed finite bounds. The full signed square-root estimate remains open along this route.

## Reproduction

Run `sage -python outer_window.py` with `matching.py` and `odd_counts.cpp` alongside it and a C++17 compiler available. From the repository's pinned Lake environment run `lake env lean proof-atlas/evidence/outer-matching/OuterMatching.lean`. To reproduce the analytic companion, build the repository’s `Verified` target, add its `.olean` directory to `LEAN_PATH`, and compile `GarciaPairs`, `SquarefreeBase`, `CoprimeSquarefree`, `OuterMatching`, and `OuterDensity` in that order in the same Lake environment. Use `lake env lean -o Module.olean Module.lean` for each and add the output directory to `LEAN_PATH`. Run `lake env leanchecker OuterDensity` to replay the module. [Pinned García sources](https://github.com/hypatiaa/FVLT/tree/6d41b6c55a782da69dff3ae569170386cc6b9bf0/Lean/projects/garcia-pair-count) · [Dependency hashes and axiom audit](DENSITY_REPLAY.txt)
