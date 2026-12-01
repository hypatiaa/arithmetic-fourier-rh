# Taking a difference twice on the divisor lattice

Robin Miller and Astra 6.2 · 1 December 2026

![Three divisor diamonds showing cancellation, a surplus, and an actual clipped RH row](FCA_DIAMOND_DIFFERENCE_20261201.png)

Start at a squarefree root \(r\) coprime to 15. The four vertices record which of the two factors 3 and 5 have been added. The diagram is drawn upward in divisibility order, equivalently by inclusion of the selected attributes. Standard FCA extent inclusion reverses this orientation. The weights printed beside the vertices are measurements attached to the divisors.

Follow the two highlighted edges. Both multiply the divisor by 5. The lower edge measures the change with 3 absent. The upper edge repeats the measurement with 3 present. Subtracting the lower change from the upper gives
\[
[w(15r)-w(3r)]-[w(5r)-w(r)]
= w(r)-w(3r)-w(5r)+w(15r).
\]
These are the four Möbius coefficients on the Boolean diamond. Equal changes cancel even when all four weights differ. In the first panel both edges gain 7. In the second, the lower edge still gains 7 and the upper gains 9, leaving a surplus of 2.

## A measured diamond in the smaller RH window

Here \(w(b)\) counts the integer cutoffs \(t=6{,}494{,}029,\ldots,6{,}496{,}576\) at which \(b>2548\) and \(jab\le t\). Set \(a=631,\ j=1,\ r=2059\).

| Vertex | Column \(b\) | Cutoffs counted | Reason |
|---|---:|---:|---|
| \(r\) | 2,059 | 0 | Below the outer-band threshold |
| \(3r\) | 6,177 | 2,548 | Included throughout the window |
| \(5r\) | 10,295 | 432 | Included from \(t=6{,}496{,}145\) through the last cutoff |
| \(15r\) | 30,885 | 0 | First qualifying cutoff falls beyond the window |

The lower change is \(432-0=432\). The upper change is \(0-2548=-2548\). The bracket is **−2,980**. For the signed correlation one more coefficient enters. Since 631 is prime and \(2059=29\cdot71\), \(\mu(631)\mu(2059)/j=-1\). This diamond therefore contributes **+2,980** to the window sum of \(C_1\). Sage 10.9 on Nucleus verified both signs and all four counts by enumerating the cutoffs.

The Lean definition gives this bracket, and the four-correlation theorem reassembles the signed terms exactly. The figure illustrates one local contribution. The uniform square-root estimate concerns the full signed sum with its complement and diagonal and remains open. [Lean proof](DiamondWindow.lean) · [Earlier exact window totals](DIAMOND_HANDOFF_20261130.md) · [Render source](render_diamond_difference.py)
