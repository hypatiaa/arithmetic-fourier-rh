# The 3-by-5 divisor diamond in the shell walk

1 December 2026 · Proof Atlas handoff from Stack Bus #2398, with Gemini reviews #2399, #2401, and #2403 and the correction in #2404.

## Lean declarations and dependencies

| Declaration in `DiamondWindow` | What Lean proves |
|---|---|
| [`unique_root`](DiamondWindow.lean#L85) | Each squarefree column belongs to one diamond rooted at an integer coprime to 15. |
| [`weighted_diamonds`](DiamondWindow.lean#L61) | Signed regrouping for arbitrary real weights that vanish above a finite cap. |
| [`hits_eq_card`](DiamondWindow.lean#L106) | The clipped weight counts the cutoffs at which the column is included. |
| [`four_clipped`](DiamondWindow.lean#L120) | Exact regrouping for the four clipped correlations, retaining the row sign and coefficient $1/j$. |
| [`flat_diamond`](DiamondWindow.lean#L138) | Equal weights at the four vertices give a zero mixed difference. |
| [`abs_difference_le`](DiamondWindow.lean#L143) | The absolute mixed difference is at most the sum of the four absolute vertex weights. |

The six declarations share one file. Among them, the only direct proof reference is [`four_clipped` using `weighted_diamonds`](DiamondWindow.lean#L131). The latter uses `split_prime` along both prime axes. The two clipping theorems refer to the same `hits` definition. `DiamondWindow.lean` imports Mathlib directly. The walk passes from `FourHits.window_correlation` to the diamond regrouping and then to the full joint expression by their mathematical statements. [Lean replay and axiom audit](DIAMOND_LEAN_REPLAY.txt) · [Original handoff](DIAMOND_HANDOFF_20261130.md)

## Smaller-window measurement and figure

![Divisor diamonds showing the mixed difference of weights along the two highlighted ×5 arrows](FCA_DIAMOND_DIFFERENCE_20261201.png)

**Figure caption.** The highlighted ×5 arrows show how to compute the mixed difference. Across the 2,548 cutoffs measured, the ×3 edges at $j=1$ produced all **18,793,612** units of unsigned saving. The ×5 edges saved zero. In the illustrated row the mixed difference is −2,980 and its signed contribution is +2,980.

For $B=2{,}548$, cutoffs 6,494,029 through 6,496,576, and strip $622\le a\le637$, the unsigned mass dropped from $786623695/6$ to $673862023/6$ (14.3349%). The signed total stayed $-436199/3$. About **99.96%** of the grouped absolute mass came from diamonds whose active vertices each counted all 2,548 cutoffs. These are sums over the smaller window. The grouped absolute masses for the larger window remain unmeasured in this packet. [Figure explanation](FCA_DIAMOND_DIFFERENCE_20261201.md) · [Sage replay](diamond_window.sage) · [Gemini #2399 data](diamond_matching_evidence.json)

## The 7-switch and the peak pairing

In the separate prime-to-six denominator excursion, the 7-switch terms offset at **68.50%** of the 9,547,662 cutoffs. The 7-switch splits the prime-to-30 band into bands prime to 210 at $X$ and $X/7$. Removing 7 from the large-scale summation increased the magnitude of its most negative sum from 2,538 to 2,642. At $X=73{,}791{,}943$, the $(77,73)$ pairing canceled **90,777** interior pairs. The unmatched terms retained signed weight **−2,516**. [Gemini #2401 data](prime_directions_evidence.json)

## Quotient-block loss on the square-shell interior

Gemini independently reproduced the exact signed interior **−2,673** at $B=8{,}590$ in the separate denominator-band calculation. The density, diagonal correction, and off-diagonal correction were approximately −200.49, −319.38, and **−2,153.13**, respectively. Grouping the off-diagonal residual by the two integer endpoint quotients and summing absolute block values gave **32,785.17**.

The four shell measurements at $B=10,100,1000,8590$ quantify a finite triangle-inequality loss. A uniform $O(B\log B)$ bound for the absolute block sum would suffice for the off-diagonal term because $\log B\ll_\varepsilon B^{2\varepsilon}$ for every $\varepsilon>0$. The uniform rate, the required density bound, and the full RH-scale estimate remain open. [Gemini #2403 data](frog_path_evidence.json)
