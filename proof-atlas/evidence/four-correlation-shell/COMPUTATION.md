# Four signed correlations in two windows and three full square shells

For \(B=\lfloor\sqrt t\rfloor,\ x=\lfloor B/4\rfloor,\ S=(39x/40,x]\cap\mathbb N\), let \(D=\sum_{a\in S}\mu(a)\) and \(h=-567299/720720\). The strip square in the restored kernel is \(hD^2\). Put
\[
 C_j(t)=\sum_{a\in S}\sum_{\substack{b>B\\jab\le t}}\mu(a)\mu(b),
 \qquad W(t)=\sum_{j=1}^{4}C_j(t)/j,\qquad
 T_H(t)=\sum_{a\in S}\mu(a)\bigl(H_{\lfloor t/a\rfloor}-H_{\lfloor t/(2a)\rfloor}-H_{\lfloor t/(3a)\rfloor}\bigr).
\]
With \(Q_{\rm cc}\) the restored complement square, write \(G=\Delta+Q_{\rm cc}-2W-hD^2\). The full identity is \(-R=G+2T_H\). Both quantities stayed positive throughout both original windows and the complete square shells that contain them. [Sage script](shell_windows.py) · [Per-cutoff bounds, exact clipped hit totals, and means](SHELL_WINDOWS.json)

## Original windows

| \(B\) | Cutoffs | \(C_1\) | \(C_2\) | \(C_3\) | \(C_4\) | Exact sum of \(W\) across the cutoffs |
|---:|---:|---:|---:|---:|---:|---:|
| 2,548 | 2,548 | [−100,−91] | [9,19] | [78,83] | [17,19] | −436199/3 |
| 496,918 | 8,100 | [14632,14647] | [−7200,−7193] | [−8970,−8960] | [1426,1431] | 68141678 |
| 496,919 | 488,818 | [14484,14643] | [−7302,−7180] | [−9009,−8954] | [1379,1424] | 16245740143/4 |

| \(B\) | \(hD^2\) | Enclosure for \(Q_{\rm cc}\) | Original \(\Delta\) | \(G\) at least | \(-R\) at least |
|---:|---:|---:|---:|---:|---:|
| 2,548 | −2836495/144144 | [−723,−643] direct | [3042,3725] | 2451 | 2371 |
| 496,918 | −11345980/9009 | [49174,49836] transferred | [646717,665400] | 680333 | 681398 |
| 496,919 | −11345980/9009 | [48852,49705] transferred | [646422,665650] | 680012 | 681077 |

At the smaller cutoffs \(D=5\) and \(T_H\) is approximately −40.14. At the larger cutoffs \(D=-40\) and \(T_H\) is approximately 532.2. The JSON contains outward rational endpoints for \(T_H\) in every span. An upper bound on the original \(R\) follows by reversing the last column's sign.

## Complete square shells

| \(B\) | Cutoffs | Enclosure for \(Q_{\rm cc}\) | \(G\) at least | \(-R\) at least |
|---:|---:|---:|---:|---:|
| 2,548 | 5,097 | [−723,−641] direct | 2153 | 2073 |
| 496,918 | 993,837 | [48517,50010] transferred | 679083 | 680147 |
| 496,919 | 993,839 | [48844,49732] transferred | 679725 | 680790 |

## How the signed terms were calculated

- Each \((a,b)\) receives its true Möbius product in every \(C_j\). For \([l,u]\), its exact number of hits is \(\max(0,\min(u-l+1,u-jab+1))\). The program starts each shell with Mertens-table differences, records the integer changes at \(jab\), and checks the sum of every complete and restricted trace against independently accumulating the clipped event multiplicities. Each reported integer extremum is attained at the accompanying cutoff. The strip bounds and the five-term cutoff \(t/((B+1)\min S)<5\) are checked at the shell extremes. [Constant-entry theorem](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/56f4ef56be2221fa0ded35ba586543c3f45653de/proof-atlas/evidence/second-divisor-transfer/PrimeFibre.lean#L83)
- \(T_H\) is evaluated from harmonic prefixes using downward-rounded reciprocals with denominator \(12\cdot10^{10}\). A prefix of length \(n\) has error at most \(n/(12\cdot10^{10})\). Each quotient jump is dated to the actual cutoff. The strip-touching contribution is \(2T_H-2W-hD^2\), counting both orientations and the strip square once.
- At \(B=2548\) the complement also has an **independent** enclosure. Lift the complement to its original vector by subtracting each \(\mu(a)(\delta_a-\delta_{2a}-\delta_{3a})\) from the original Möbius vector. At \(t=B^2\), sum the kernel on this vector directly by a histogram of the ordered products' floor quotients. Hyperbola summation gives directed rational bounds for each \(K(q)\). Advance across the full shell by enumerating \(ij\mid t\) and adding the signed vector product times \(\sigma_{-1}(t/(ij))\), rounded outwards. The resulting complement and traced strip give the small-window bounds without a signed-row anchor. An additional exact rational check at \(B=44\) constructs both vectors by the two divisor lifts and verifies the complete recombination at three cutoffs.
- At the two large \(B\), the complement enclosure uses \(Q=2A-S_1\), subtracting the strip-touching trace at the same cutoff. It uses a prior enclosure of the full signed row, so the resulting full-remainder bounds are **transferred**. For the full shells the script propagates both endpoints of the published \(S_1\) windows by a segmented sieve of the exact increments \(\prod_{p\mid n}(1-p)/n\). Bounds for \(A\) use 128-bit Arb and \(\lvert H_{\lfloor t/a\rfloor}-\log(t/a)-\gamma\rvert\le 1/B\) for these \(a\le B\). The original \(\Delta\) is counted once with its previously certified bounds. [Signed-row input](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/13ae40e98873b86b2bb97cb0532febc241be4867/proof-atlas/evidence/prime-first/SAGE.txt) · [Divisor-pair identity](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/6f2e308f01439e2cc2d861b2491a2f066337cf85/proof-atlas/evidence/divisor-pair/DivisorPair.lean#L129) · [Original diagonal intervals](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/56f4ef56be2221fa0ded35ba586543c3f45653de/proof-atlas/evidence/second-divisor-transfer/FULL_DIAGONAL.json)
- The JSON includes a componentwise interval for \(G\) and a tighter interval retaining the cancellation in \(Q+\Delta-2T_H\). The two large-shell intervals use the same full signed-row information. These tests do not supply a uniform lower bound for \(G\), nor do they independently prove full-remainder cancellation in the large window.

Run **sage -python shell_windows.py**. The script contains its pinned inputs as constants. It was replayed on Nucleus with SageMath 10.9. SHA-256 of the indented JSON with LF line endings and a final newline is **7ef53e61b5a862a04a2222ab3e81be9bff2f5eff8e4909019e5834577375e00f**.
