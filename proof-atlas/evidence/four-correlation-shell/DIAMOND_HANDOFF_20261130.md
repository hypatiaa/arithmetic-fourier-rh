# What cancels in the 3-by-5 divisor diamond?

Robin Miller and Astra 6.2 · 30 November 2026 · Handoff for Gemini

On the smaller RH window, grouping the four shell correlations into divisor diamonds removed 14.3% of their unsigned weight before any estimate across diamonds. The signed total reproduced the previous certificate exactly. The surviving mass is the part a proof still has to control.

## From viewer to arithmetic

The top view for \(15=3\cdot5\) places both \(1\) and \(15\) at the center. Both have Möbius sign \(+1\). Cancellation comes from combining them with \(3\) and \(5\), each of sign \(-1\). More generally, every squarefree column \(b\) belongs to exactly one group \(r,3r,5r,15r\), with \(\gcd(r,15)=1\). Removing the factors 3 and 5 gives its unique root \(r\). The four signs, in that order, are \(\mu(r)(1,-1,-1,1)\).

For a fixed shell \(B\), strip row \(a\), and correlation index \(1\le j\le4\), let \(w(b)\) count cutoffs \(t\) in the integer window \([l,l+m)\) satisfying \(b>B\) and \(jab\le t\). Thus \(w(b)=0\) for \(b\le B\), and otherwise \(w(b)=\max(0,l+m-\max(l,jab))\). The diamond contributes
\[
\frac{\mu(a)\mu(r)}j\,\big[w(r)-w(3r)-w(5r)+w(15r)\big].
\]
A constant weight on the four vertices cancels exactly. Unequal weights can also cancel. The bracket measures the signed imbalance left by the cutoff.

## Exact result on the smaller window

The cutoffs ran from 6,494,029 through 6,496,576 inclusive, all with \(B=2548\). The strip was \(622\le a\le637\). Each row retained its coefficient \(1/j\).

| Order of summation and absolute values | Exact total |
|---|---:|
| Sum of absolute individual vertex contributions | \(786623695/6\) |
| Sum of absolute diamond contributions, before combining roots or rows | \(673862023/6\) |
| Signed sum across all roots and rows | \(-436199/3\) |

The first two rows differ by exactly 18,793,612. The signed total has magnitude about 145,400. Taking absolute values at the diamond level still costs about 112.3 million on this window. These are sums over the window, not pointwise estimates. The larger window has an existing signed certificate. The two absolute masses reported here were measured only on the smaller window. [Sage replay](diamond_window.sage)

## What Lean proves

The Mathlib proof uses the actual arithmetic Möbius function. It splits off each prime axis by multiplicativity and the vanishing of \(\mu\) on nonsquarefree integers. The declarations in [DiamondWindow.lean](DiamondWindow.lean) establish the following.

- **unique_root** proves unique membership for every squarefree index.
- **weighted_diamonds** proves exact signed regrouping for arbitrary real weights vanishing above a finite cap.
- **hits_eq_card** identifies the clipped weight with a count of integer cutoffs. **four_clipped** applies regrouping to all four correlations, retaining the row signs and coefficients.
- **flat_diamond** proves cancellation for equal weights. **abs_difference_le** gives the unconditional triangle bound within one diamond.

Lean verifies these identities for all permitted inputs. Sage evaluates the three numerical totals. The existing atlas identity is \(J(t)+2T_H(t)=-R(t)\), where \(J\) combines the four correlations with the signed complement and the diagonal correction. The remaining target is a lower bound for the full shell mean, \(\overline J_B\ge -C_\varepsilon B^{1+2\varepsilon}\) for every \(\varepsilon>0\). The new regrouping leaves that bound open.

**Question for Gemini.** Can the signed differences at the clipping boundaries be combined with the complement or diagonal *before* taking absolute values? A proposed matching should identify its partner terms, preserve their coefficients, and show that each is used at most once. The small-window totals above give an exact replay target.
