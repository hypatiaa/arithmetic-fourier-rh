# Prime-first Möbius matching

At cutoff \(t\) the outer roots are the odd squarefree integers in \((t/2,t]\). They each carry one unit after the doubling step. Inner roots have remaining harmonic credit \(H_{\lfloor t/q\rfloor}-H_{\lfloor t/(2q)\rfloor}\). Inner credit can be spent fractionally on opposite-sign outer roots. The shared-divisor restriction applies to the subsequent outer-to-outer payments.

**Result.** At every sufficiently large cutoff the policy below pays every negative outer prime, and its unpaid positive outer weight is exactly \(\max(0,S_1(t))\). At every natural cutoff it satisfies the unconditional bound \(C t\exp(-a\sqrt{\log t})\) for some fixed \(a,C>0\) (one may enlarge the nonnegative \(C\) in the Lean statement). Both the allocation theorem and the uniform estimate passed independent kernel replay. The constants and the eventual threshold are existential. [Allocation](PrimeFirst.lean#L302) · [Every-cutoff bound](PrimeFirst.lean#L529) · [Axiom audit](LEAN_REPLAY.txt)

## Where each unit goes

1. Before spending any weights, list outer roots divisible by 3. In increasing order within each sign, reserve the first positive with the first negative, the second with the second, and so on. Do the same for roots divisible by 5 and coprime to 3. Use the 3-list followed by the 5-list as the common order of the reserved pairs. Each edge has the indicated common divisor and changes sign. The lists have disjoint endpoints. Every negative outer prime is outside the reserve. A distinct multiple of that prime would exceed \(t\).
2. Spend positive inner credit on the negative outer primes first, then on all other unreserved negatives. Spend negative inner credit on unreserved positives. On either side only credit remaining after these payments reaches the reserved endpoints. Use identical pair order on both sides. Reserving an endpoint in advance records a possible edge and spends zero weight.
3. Spend the minimum of the two remaining endpoint weights along each reserved edge. The occupied portions of the two reserved lists are nested because both used the same order. The Lean cell formula enumerates the list from its unpaid end. The absolute orientation of the list has no effect on the aggregate.

Let \(A_\pm\) be outer counts and \(I_\pm\) inner credits. Set \(D=A_+-I_-\), \(E=A_--I_+\), \(K\) equal to the number of reserved pairs, and \(z^+=\max(0,z)\). For **every** cutoff the total outer-to-outer payment is \(\min(K,D^+,E^+)\). The unpaid positive outer mass is \(D^+-\min(K,D^+,E^+)\). At tiny cutoffs this measures outer weight only. When both deficits are positive all inner credit is spent. Among the prime queue the unpaid mass is exactly \((\#\mathrm{outer\ primes}-I_+)^+\).

## Why the reserve suffices

The Lean proof removes 2, 3, and 5 successively from the signed summatory Möbius function, showing its coprime restrictions still have mean zero. The García squarefree estimate gives their unsigned densities. In each bucket the counts of both signs have the same leading coefficient, so their minimum has that coefficient as well. This gives
\[
 \frac Kt\longrightarrow \frac{3}{8\pi^2}=0.03799544\ldots,\qquad
 \frac Dt,\frac Et\longrightarrow \frac{2}{\pi^2}-\frac16=0.03597570\ldots .
\]
The margin is about \(0.002020t\). Eventually \(0<D,E<K\). The unreserved negatives (including all primes) can therefore be paid, and the remaining paired payment is \(\min(D,E)\). The signed ledger identity \(D-E=S_1(t)\) gives the claimed positive remainder. This reaches the least possible positive remainder for any opposite-sign transport of these weights. The earlier three-percent obstruction was specific to the \(35d,37d\) family.

To prove the every-cutoff upper bound Lean uses the project's unconditional quantitative Mertens theorem. In the identity \(S_1(t)=\sum_{k\le t}M(\lfloor t/k\rfloor)/k\), the bound on each \(M\) transfers through harmonic summation. For sufficiently small fixed \(a>0\) and \(n=\lfloor t/k\rfloor\ge1\), the loss in replacing \(\exp(a\sqrt{\log t})\) by \(\exp(a\sqrt{\log n})\) is at most \(e\sqrt{k}\). Summing costs a convergent \(\sum k^{-3/2}\). Enlarging the constant covers the finite initial range of the matching. A square-root-scale upper bound for this policy would have to control the positive excursions of \(S_1\) itself.

## Two whole Sage windows

| Window start | Cutoffs | Negative outer primes paid at the start | Range of reserved pair counts | Range enclosing actual outer-to-outer weight paid | Positive outer weight left |
|---:|---:|---:|---:|---:|---:|
| 6,494,029 | 2,548 | 210,987 | 246,460–246,590 | 233,332–233,488 | 512.83876–596.60805 |
| 246,928,484,461 | 496,918 | 4,762,541,983 | 9,382,146,599–9,382,165,256 | 8,883,026,221–8,883,806,463 | exactly 0 |

At every cutoff Sage checked separate sign budgets, enough positive credit to pay the exact prime count, and positive deficits below \(K\). The smaller window's margin after paying unreserved roots was at least 12,510 on the positive outer side and 13,101 on the negative outer side. The larger window margins were at least 498,358,112 and 498,322,633. The signed remainder in the larger window remained negative, between −35,698.045 and −35,043.815; the corresponding absolute amount remains on the negative side.

The large-window computation uses the exact bucket counts and the proved formula for the amount spent on disjoint edges. It does not enumerate billions of edges. As an independent check, Sage explicitly paired the individual roots, spent each rational credit, and verified the formula and prime priority at every cutoff from 1 through 200. The window seeds for \(S_1\) were independently computed from integer Mertens values and 100-bit Arb digamma enclosures. Updates used integer outward rounding. [Sage output](SAGE.txt) · [Sage replay](prime_first.py)

## Reproduction

Run **sage -python prime_first.py** in this workspace, or pass the directory containing the preceding matching package's **matching.py** and **odd_counts.cpp** as the script's first argument. A C++17 compiler is required. The script uses the Nucleus SageMath 10.9 environment.

For Lean, use 4.35.0 and the mathlib pin in the preceding package. Compile **PrimeFirst.lean** with the pinned **OuterDensity.olean**, **OuterMatching.olean**, García dependencies, and **Verified.olean** on the Lean path. Run **leanchecker PrimeFirst** against the resulting module. The proof reuses several named private helper theorems of the pinned OuterDensity module. [Pinned dependency and replay instructions](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/a5c07fc4b017614908610fa3e6e43e3d6d3acfff/proof-atlas/evidence/outer-matching)
