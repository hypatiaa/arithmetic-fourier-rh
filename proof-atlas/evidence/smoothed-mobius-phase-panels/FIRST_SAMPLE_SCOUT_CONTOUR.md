# First Sage sample. Shifted contours on Scout

The original target is the Lean proposition `firstSampleBox` at \(s_0=61/50+i\,12000701331193/4\) for \(L(s)=(1-3^{-s})\zeta(s)\). This follow-up uses Scout, Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and Mercuri–Mehta's pinned Riemann–Siegel library at `af5c233dc3916fb515e39cd8c3902b1c7615c2bf`. All bounds below are unconditional. [Original Lean statement](https://github.com/hypatiaa/FVLT/blob/c28b992e586cd25f04008d87fa5eda3603ae2381/Lean/projects/smoothed-mobius-phase-panels/FirstPhasePanel.lean) · [Pinned zeta project](https://github.com/smmercuri/zeta/tree/af5c233dc3916fb515e39cd8c3902b1c7615c2bf)

## What the calculation encloses

Write \(t=\Im s_0\), \(a=691008+\tfrac12\), and \(\widetilde s_0=1-\overline{s_0}\). The integrals use \(z=a+(1+i)w\). The trapezoidal approximation uses 1,537 nodes from \(w=-6\) through \(w=6\) at spacing \(1/128\). Sage evaluates the two integrands at each exact rational node with complex balls. It evaluates the two 691,008-term sums independently of Sage's built-in zeta function.

| Quantity | Scout result |
| --- | --- |
| Euler-weighted contour correction, rounded center | \(1.5078078812284070\cdot10^{-8}+3.2341753618821008\cdot10^{-8}i\) |
| Certified allowance for weighted quadrature error | \(2.543\cdot10^{-17}\) |
| Center of resulting sample ball, rounded | \(0.73705021687961833218+0.05413647822762537177i\) |
| Upper distance to the original Lean disk center, including quadrature error | \(5.349\cdot10^{-13}<10^{-11}\) |

The sample ball before adding the quadrature allowance is in the replay log. The tabulated upper bounds are rounded outward. [Sage source](check-first-sample-contour.py) · [Scout Sage replay](FIRST_SAMPLE_SCOUT_SAGE.log)

## Error derivation for the Sage replay

Let \(F_s(w)=\exp(E_s(w))/(2i\sin(\pi z))\) with \(E_s(w)=-s\log z+i\pi z^2\), using the right half-plane logarithm locally. For the real tails use the slanted branch of the original contour. Mercuri–Mehta's `phase_le` gives phase at most \(-3u^2+u\), \(u=|w|\), since \(B=|t-2\pi a^2|/a<1\). The ball script verifies this numerical comparison. On the whole real contour \(|z|>1\), \(|z|\le a+2u\), and \(|z|^{-\Re s}\le32(1+u)\) for both choices of \(s\). For the negative real part this follows from \(-\Re s=11/50<1/4\) and \(a+2u\le32^4(1+u)^4\). The kernel denominator has modulus at least \(1\). For \(u\ge6\), \(-3u^2+u\le-2u^2\) and \(1+u\le7u/6\). Including the speed \(|1+i|\) and both ends, the tail is bounded by \(64e^{-72}<2^{-66}\).

For a complex \(w\)-disk of radius \(1/8\) centered at \(x\in[-6,6]\), \(|z-a|<10\) and \(\Re z>0\). If \(|\Im z|\ge1/8\), \(|\sin(\pi z)|\ge\sinh(\pi/8)>1/4\). Otherwise \(|\Re z-a|<3/8\), since \(\Re z-a=\Im z-2\Im w\). Then \(|\sin(\pi z)|\ge\sin(\pi/8)>1/4\) because \(a\) is a half-integer. Thus the integrand is holomorphic on these disks.

The exact derivative is \(E'_s(w)=(1+i)(2\pi i z^2-s)/z\). Factoring \(z^2-a^2\), using \(|t-2\pi a^2|<a\), \(|\Re s|<2\), and \(2\pi<6.3\), gives \(|E'_s(w)|<200\). The numerator can therefore grow by at most \(e^{25}\) from the real center. At each real center the power amplitude is at most \(32\), since \(|z|\le a+12<32^4\) and the negative real part has magnitude \(11/50\). The phase is at most \(1/12\) throughout the real interval and at most \(-102\) at the two endpoints. These estimates and the denominator bound give disk suprema \(M=10^{15}\) everywhere and \(M_e=64e^{-77}<2^{-71}\) on the endpoint disks.

Apply Cauchy's estimate to \(g(x)=F_s(x/128)\) on disks of radius \(16\), then Euler–Maclaurin of order \(48\) on \([-768,768]\). The bounded periodic Bernoulli polynomial satisfies \(|B_p(x)|/p!\le4/(2\pi)^p\) on one period. After scaling back by \(h=1/128\), the integral remainder is at most \(48 M\,48!/96^{48}\). The endpoint correction with derivative order \(2k-1\) is at most \((8h M_e/6)(2k-1)!/96^{2k-1}\). Each factorial ratio is at most one for \(1\le k\le24\), so the sum is at most \(32hM_e\). Multiplying the two errors by \(3/2>\sqrt2\) and adding the real tails gives less than \(7\cdot10^{-18}\) per contour. The Sage script bounds \(|\chi(s_0)|<1\) and \(|1-3^{-s_0}|<2\) by complex balls for the final error propagation. [Euler–Maclaurin proof](https://github.com/smmercuri/zeta/blob/af5c233dc3916fb515e39cd8c3902b1c7615c2bf/Zeta/Summation/Basic.lean) · [Bernoulli bound](https://github.com/smmercuri/zeta/blob/af5c233dc3916fb515e39cd8c3902b1c7615c2bf/Zeta/Gamma/Stirling.lean)

## Lean status

[FirstSampleContour.lean](FirstSampleContour.lean) proves the exact truncation bound \(10^{-18}\) separately for each contour at \(|w|=6\). The proof uses a separate, weaker phase coefficient bound \(B\le2\), obtained from Mathlib's six-decimal bounds on \(\pi\), and a Gaussian majorant. It also proves the combined bound with any complex multiplier, including \(\chi(s_0)\).

[FirstSampleQuadrature.lean](FirstSampleQuadrature.lean) proves the scaled integral-remainder bound \(4.3\cdot10^{-18}\) from the explicit derivative cap \(\|g^{(48)}(x)\|\le10^{15}\,48!/16^{48}\). Both files passed target-module kernel replay on Scout. All seven audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`. [Scout kernel replay and hashes](FIRST_SAMPLE_SCOUT_LEAN.log)

The [48th-derivative follow-up](FIRST_SAMPLE_SCOUT_DERIVATIVE.md) proves the cap for both actual integrands and replays the resulting integral-remainder estimate. The endpoint corrections and the verified arithmetic at the nodes, in \(\chi\), and in the short sums remain.
