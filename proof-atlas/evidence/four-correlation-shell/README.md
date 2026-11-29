# Four shell-weighted Möbius correlations and the signed complement

Let \(B=\lfloor\sqrt t\rfloor\), \(x=\lfloor B/4\rfloor\), and \(S=(39x/40,x]\cap\mathbb N\). Write \(D=\sum_{a\in S}\mu(a)\), \(h=-567299/720720\), and let \(Q_c\) denote the twice-transferred form restricted to the square on \([1,x]\setminus S\), with the first squares restored. The contribution from each correlation and the harmonic term are
\[
C_j(t)=\sum_{\substack{a\in S,\ b>B\\jab\le t}}\mu(a)\mu(b),\quad
T_H(t)=\sum_{a\in S}\mu(a)\left(H_{\lfloor t/a\rfloor}-H_{\lfloor t/(2a)\rfloor}-H_{\lfloor t/(3a)\rfloor}\right).
\]
Define \(J(t)=\Delta(t)+Q_c(t)-2\sum_{j=1}^4 C_j(t)/j-hD^2\). Every ordered pair is counted once. Lean proves for \(B\ge2000\)
\[
J(t)+2T_H(t)=-R(t).
\]
The threshold ensures every strip entry has the same restored coefficient \(h\) throughout its shell. The proof returns the unrestricted column to its original divisor coordinates, restores the harmonic row by Möbius inversion, and collects the three truncated tails into the four coefficients \(1,1/2,1/3,1/4\). [Four row coefficients](FourRows.lean#L66) · [Joint identity](FourJoint.lean#L73)

## Uniform lower bound

Lean bounds \(|T_H(t)|\le K B\) at every cutoff. Comparing each strip endpoint prefix with the existing \(A(m^2)\) theorem controls the harmonic weight change. Removing that term from the known unconditional estimate for \(R\) gives constants \(a>0,\ C,L\ge0\) with
\[
J(t)\ \ge\ -C t\,e^{-a\sqrt{\log t}}-L(1+B)
\quad\text{for every natural }t.
\]
The finite initial segment is absorbed in \(L\). This gives an unconditional lower bound with sublinear loss. The new work carries the previously proved decay rate to the actual complement and four signed correlations. [Harmonic bound](StripHarmonic.lean#L111) · [All-cutoff joint bound](JointBounds.lean#L26)

## What the shell weights measure

For the integer window \([l,l+m)\), a pair with threshold \(n=jab\) occurs exactly \(\min(m,\max(0,l+m-n))\) times. On \([B^2,(B+1)^2)\) this recovers the full shell weight. Lean proves the weighted sum equals the sum of the pointwise correlations, including partially clipped and empty windows. [Clipped-window theorem](FourHits.lean#L21)

Sage 10.9 checked all four signed hit totals against the pointwise traces throughout the two requested windows and the three complete shells containing them. Each lower bound in the table holds at every cutoff of the corresponding segment.

| Inclusive window segment | Cutoffs | Sum over cutoffs of \(\sum_j C_j/j\) | Lower bound on \(J\) | Lower bound on \(-R\) |
|---|---:|---:|---:|---:|
| 6,494,029–6,496,576 | 2,548 | −436199/3 | 2,451 | 2,371 |
| 246,928,484,461–246,928,492,560 | 8,100 | 68141678 | 680,333 | 681,398 |
| 246,928,492,561–246,928,981,378 | 488,818 | 16245740143/4 | 680,012 | 681,077 |

On the smaller shell the complement was also computed directly from its own signed vector. On the two larger shells the complement enclosure uses the independently bounded full form and subtracts the strip at the same cutoff. These enclosures retain the original diagonal. Independent exact rational ordered-pair checks were also run at three cutoffs on a small shell. [Computation and inputs](COMPUTATION.md) · [Certificate](SHELL_WINDOWS.json) · [Sage replay](shell_windows.py)

## The remaining lower bound

Write \(\overline J_B=(2B+1)^{-1}\sum_{t=B^2}^{(B+1)^2-1}J(t)\). Lean proves that the difference between this mean and the previously checked shell mean of \(Q\) is \(O(B)\). Consequently the family of estimates
\[
\overline J_B\ \ge -O_\varepsilon(B^{1+2\varepsilon})\quad(\varepsilon>0)
\]
is equivalent to the Riemann hypothesis. Finite positivity and the unconditional sublinear lower bound leave this family open. [Shell-mean comparison and equivalence](JointBounds.lean#L41)

## Replay

Six theorem modules and the audit were compiled with warnings as errors and independently kernel-checked with Lean 4.35.0 and mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. With the previous [second transfer](../second-divisor-transfer/README.md), [shell-ramp module](../hard-pair-bridge/ShellRamp.lean), and their dependencies available, compile FourRows, StripHarmonic, JointShell, FourHits, FourJoint, JointBounds, and ShellAudit. Run **sage -python shell_windows.py** to regenerate the numerical certificate. [Hashes and axiom audit for all 22 theorems](LEAN_REPLAY.txt)
