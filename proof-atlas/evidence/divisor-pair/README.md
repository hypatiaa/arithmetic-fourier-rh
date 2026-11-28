# Divisor pairs in the harmonic Möbius row

For every natural cutoff \(t\), let \(B=\lfloor\sqrt t\rfloor\). Lean proves
\[
 S_1(t)=2A(t)+\Delta(t)+R(t),\qquad |A(t)|\le C B,\qquad 0\le\Delta(t)\le 9B.
\]
The constant \(C\) is independent of \(t\). The left side is the same signed row used by the prime-first matching walk. The proof uses its unconditional quantitative Mertens estimate. [Identity](DivisorPair.lean) · [Square-root estimates](DivisorPairBounds.lean) · [Axiom and kernel replay](LEAN_REPLAY.txt)

## What is being bounded

Write \(H_n=\sum_{r=1}^n 1/r\), \(K(x)=\sum_{r\le x}\lfloor x/r\rfloor/r\), \(D(x)=\zeta(2)x-K(x)\), and \(V=\sum_{a\le B}\mu(a)/a\). Then
\[
 A=\sum_{a\le B}\mu(a)H_{\lfloor t/a\rfloor},\quad
 \Delta=\sum_{a\le B}\mu(a)^2D(t/a^2),\quad
 R=\sum_{\substack{a,b\le B\\a\ne b}}\mu(a)\mu(b)D(t/(ab))-\zeta(2)tV^2.
\]
The pair sum counts both orientations. The leading term in \(D(t/d)\) uses the real quotient \(t/d\), and \(K\) uses the integer quotient. Lean represents \(\zeta(2)\) by \(\pi^2/6\) and uses mathlib's Basel theorem.

Truncating the Möbius inverse at \(B\) gives an error whose convolution square vanishes below \((B+1)^2\). This proves the identity. For \(\Delta\), Lean bounds \(D(x)\) between \(1/4\) and \(3+\log x\) on the rational inputs \(x=t/d\ge1\), then sums the logarithms before estimating. For \(A\), subtracting \(\log(t/B)\) from each weight leaves at most \(2B\) in absolute value. The common part is a multiple of \(M(B)\) and uses an unconditional estimate for \(M\). [Proof of the finite expansion](DivisorPair.lean) · [Proofs of the estimates](DivisorPairBounds.lean)

## Common multipliers and the remaining estimate

For a reduced pair \(i<j,\ (i,j)=1\), the endpoints are \(gi,gj\). The sign separates as \(\mu(i)\mu(j)\) times a nonnegative weight \(W_t(i,j)\) summing \(\mu(g)^2D(t/(g^2ij))\) over \(g\le B/j\) coprime to \(ij\). The theorem **common_fiber** proves this identity along each ray. For any selection with at most \(w\) positive numerators per height and \(i\le j\), Lean gives, in one orientation,
\[
 \sum_j\sum_{i\ {\rm selected}} W_t(i,j)
 \le w B(3+\log t)H_B.
\]
This handles, for example, the pairs with \(1\le j-i\le w\) across all heights. Fixed width therefore costs \(O(\sqrt t\log^2(2t))\) before any use of the signs. Doubling accounts for the two orientations. [Common-multiplier theorems](CommonMultipliers.lean)

For \(B/2<q\le B\), the only multiplier is \(g=1\). Let \(P\) be the number of primes in \((B/2,B]\). Distinct primes \(p,q\) give positive signs, and **upper_prime_mass** proves that these ordered pairs alone contribute at least \(P(P-1)/4\). By the prime number theorem this lower bound has order \(t/\log^2 t\). The asymptotic inference uses the classical theorem on paper. The finite lower bound is kernel-checked. Thus summing unsigned bounds across the full range cannot give square-root growth. [Finite lower bound](CommonMultipliers.lean) · [Prime number theorem](https://arxiv.org/abs/cs/0509025)

| Window start | Primes in upper half of divisor box | Ordered distinct prime pairs | Positive weight from these pairs | Square subtracted in \(R\) |
|---|---:|---:|---:|---:|
| 6,494,029 | 167 | 27,722 | 42,339.65114 | 1.10306 |
| 246,928,484,461 | 19,383 | 375,681,306 | 570,427,323.23374 | 9.69103 |

These are measurements at the two **starting cutoffs**. Exact integer counts group the floor kernel by its quotient. Arb encloses the prime-pair weight and the square at 128 bits. At the smaller start the **entire** \(R\) is about −2,708.17. Other pairs must therefore contribute about −45,046.71 in total. [Prime-pair calculation](prime_pairs.py) · [Both starting values](PRIME_PAIRS.json) · [Independent full expansion at the smaller start](QUADRATIC_SAGE.json)

For the full \(R\), Lean proves an unconditional upper bound at every cutoff,
\[
 R(t)\le C_1 t\exp(-a\sqrt{\log t})+C_2\lfloor\sqrt t\rfloor
\]
for some \(a>0,\ C_1,C_2\ge0\). This estimate comes from the signed row and the two component bounds. Improving it to \(O(\sqrt t)\) requires a signed comparison across the large families of primitive pairs. The finite sign sweep proves \(R(t)<0\) for \(1\le t\le6{,}496{,}576\). Its closest certified upper endpoint to zero is −0.119146320 at \(t=28\). The sweep uses outward-rounded integer arithmetic in Sage. [Every-cutoff Lean bound](CommonMultipliers.lean) · [Finite certificate](scan_pairs.py) · [Certificate output](PAIR_SCAN.json)

## The smaller matching window

The prime-first capacities were checked separately at all 2,548 cutoffs, giving unpaid positive weight \(\max(0,S_1(t))\) on this window. At its first cutoff the outer imbalance is \(+1059\), the inner harmonic weight is approximately \(-462.392\), and \(596.608\) survives. The direct row enclosure gives \(0<U(t)<0.235\sqrt t\) throughout. The reduced heights 2–8, 9–32, 33–128, and 129–2548 contribute about −2,253, +3,202, −2,154, and −1,502 to the ordered off-diagonal at the start. At \(t=36\), reversing only the sign at 6 makes the pair remainder positive. These two checks rule out a fixed nonpositive sign for every height band and a sign certificate based only on squarefree support and the signs at primes. [Direct row replay](replay.py) · [Window output](SAGE.json) · [Pair replay and sign control](quadratic.py) · [Previous capacity certificate](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/13ae40e98873b86b2bb97cb0532febc241be4867/proof-atlas/evidence/prime-first/SAGE.txt)

## Reproduction

Use Lean 4.35.0 and mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. Build the pinned matching dependencies and **PrimeFirst** first. With those object directories on the Lean path, compile **DivisorPair**, **DivisorPairBounds**, **CommonMultipliers**, and **DivisorPairAudit** in this order. For each module run `lean -j2 -DwarningAsError=true -o NAME.olean NAME.lean` and then `leanchecker NAME`. The replay lists the SHA-256 of each compiled source and the axioms of all 15 public theorems. Run the four Python files with `sage -python` to reproduce the numerical results. [PrimeFirst source](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/13ae40e98873b86b2bb97cb0532febc241be4867/proof-atlas/evidence/prime-first/PrimeFirst.lean) · [OuterMatching build and source pins](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/a5c07fc4b017614908610fa3e6e43e3d6d3acfff/proof-atlas/evidence/outer-matching) · [Lean replay](LEAN_REPLAY.txt)
