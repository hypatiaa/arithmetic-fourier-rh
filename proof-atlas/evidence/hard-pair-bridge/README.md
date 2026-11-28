# From the signed divisor pairs to the Riemann hypothesis

The downstream bridge is kernel-checked. For \(1/2\le a<1\), an eventual upper bound \(R(t)\le Ct^a\) implies that \(\zeta(s)\ne0\) for \(\Re s>a\). The family of such upper bounds for every \(a=1/2+\varepsilon\), \(\varepsilon>0\), is equivalent to mathlib's RiemannHypothesis. The endpoint upper bound \(R(t)\le C\sqrt t\) is sufficient. The missing input is the arithmetic estimate itself. [Fixed-strip theorem](Downstream.lean#L94) · [One-sided equivalence](Downstream.lean#L101) · [Downstream proof path](DOWNSTREAM.md)

## One signed sum per square shell

Take \(B=\lfloor\sqrt t\rfloor\), \(N=2B+1\), and \(\sigma_{-1}(k)=\sum_{d\mid k}1/d\). Define the integer weight
\[
 H_B(n)=\min\{N,\max(0,(B+1)^2-n)\}.
\]
This counts cutoffs \(B^2\le t<(B+1)^2\) with \(n\le t\). Define
\[
 J(B)=\frac1N\sum_{1\le a,b\le B}\mu(a)\mu(b)
       \sum_{k\le (B+1)^2}\sigma_{-1}(k)\,H_B(kab).
\]
Both orientations and the diagonal enter. Every positive and negative term uses the same integer-product threshold. In the code **rampForm** is the numerator and **negMean** is \(-J(B)\). [Cutoff count](ShellRamp.lean#L12) · [Identity for the whole shell](ShellRamp.lean#L56)

**The remaining arithmetic lemma is a lower bound on \(J(B)\).** The statement
\[
 \forall\varepsilon>0\quad\exists C_\varepsilon\ge0\quad
 J(B)\ge -C_\varepsilon B^{1+2\varepsilon}
 \quad\text{for all sufficiently large integers }B
\]
is equivalent in Lean to RH. A uniform lower bound \(-CB\) suffices. An arithmetic proof would have to obtain the lower bound independently. [Equivalence for each exponent](ShellRamp.lean#L122) · [RH equivalence](ShellRamp.lean#L147) · [Pure square-root implication](ShellRamp.lean#L78)

To see why the average suffices, let \(K(n)=\sum_{k\le n}\sigma_{-1}(k)\) and \(Q(t)=\sum_{a,b\le B}\mu(a)\mu(b)K(\lfloor t/(ab)\rfloor)\). The squared sum in the old definition cancels exactly, leaving \(R(t)=-Q(t)-\Delta(t)\). Also \(S_1(t)=2A(t)-Q(t)\). Lean proves \(|S_1(t+1)-S_1(t)|\le1\) from multiplicativity and the value of its increment on prime powers. Thus \(S_1\) varies by at most \(2B\) within a square shell, and \(|A|\le C_0B\). In particular \(|S_1(t)+J(B)|\le (2+2C_0)B\) uniformly. This passes from the shell average back to every cutoff before the one-sided Mellin theorem is applied. For the pure endpoint, even a single \(u\) in each shell with \(Q(u)\ge-CB\) suffices. [Full signed identity](QuadraticBridge.lean#L12) · [Increment bound](SquareShell.lean#L26) · [One sample per shell](SquareShell.lean#L81) · [Uniform approximation](ShellRamp.lean#L86)

## A failed positivity argument

The floor kernel has a negative direction of quadratic size. For \(10000m^2\le t\le11000m^2\), restrict the two indices to the union of \(62m<a\le63m\) and \(75m<a\le76m\). Write \(u,v\) for the weight sums on these two bands. Lean computes the restricted form exactly as \(5(u+v)^2/2-3v^2/2\). Giving each member of the first band weight \(+1\) and each member of the second band weight \(-1\) gives \(-3m^2/2\). With zero weights elsewhere this defeats a uniform linear-in-\(B\) lower bound for arbitrary balanced signs, already at \(B=100m\). The control uses synthetic signs. For the actual Möbius weights in the three shells below, this restricted form is positive. The full-form proof must use more than bounded entries and balance of the signs. [Two-band identity and counterexample](QuadraticBridge.lean#L76)

## Sage tests of the actual remaining quantity

Each reported interval encloses the average \(J(B)\) over the **entire** square shell that meets a previous test window. The smaller average is negative. All three exceed the trial lower bound \(-B\).

| \(B\) | Cutoffs averaged | Enclosure for \(J(B)\) | Actual two-band contribution to \(Q\) |
|---:|---:|---:|---:|
| 2,548 | 5,097 | [−635, −545] | 8.5 |
| 496,918 | 993,837 | [34,396, 35,057] | 12,458.5 |
| 496,919 | 993,839 | [34,573, 35,234] | 12,458.5 |

Sage checks the two finite forms directly in exact rationals for \(0\le B\le13\). For the larger shells it computes \(Q=2A-S_1\). It transports a previously certified signed-row enclosure to every cutoff using the exact numerator \(\prod_{p\mid n}(1-p)\) of the increment, directed integer division, and a segmented sieve. For \(A\), each \(H_{\lfloor t/a\rfloor}\) is within \(1/B\) of \(\log(t/a)+\gamma\) in these shells, so the absolute approximation cost is at most 1; the remaining logarithms use 128-bit Arb. This bounds the shell mean without enumerating all pairs. Run **sage -python shell_windows.py**. [Source](shell_windows.py) · [Output](SHELL_WINDOWS.json) · [Input signed-row enclosures](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/13ae40e98873b86b2bb97cb0532febc241be4867/proof-atlas/evidence/prime-first/SAGE.txt)

## Lean replay

The four modules contain 24 public theorems. Their independent kernel replays use Lean 4.35.0 and mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. With the pinned FiveCredit and PrimeOffsets dependencies on LEAN_PATH, compile Downstream and QuadraticBridge, followed by SquareShell, ShellRamp, and ShellAudit. The source hashes and axiom lists are in the replay. [Predecessor and imports](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/23d939601798d44c212b12290392e6cbe4d860bf/proof-atlas/evidence/unused-five-credit) · [Axiom audit](ShellAudit.lean) · [Replay](LEAN_REPLAY.txt)
