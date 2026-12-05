# First Sage sample in Lean

At \(s_0=61/50+i\,12000701331193/4\), the target is the original ten-decimal enclosure of \(L(s_0)=(1-3^{-s_0})\zeta(s_0)\). See [FirstPhasePanel.lean](FirstPhasePanel.lean) and the [pinned public source](https://github.com/hypatiaa/FVLT/blob/c28b992e586cd25f04008d87fa5eda3603ae2381/Lean/projects/smoothed-mobius-phase-panels/FirstPhasePanel.lean).

## Replayed on Nucleus

- [FirstSampleEulerFactor.lean](FirstSampleEulerFactor.lean) proves the following box for \(1-3^{-s_0}\). Its proof checks the amplitude by rational powers and the phase with the Enclosure library's binary-splitting certificates for logarithm, cosine, and sine.

  | Component | Certified lower endpoint | Certified upper endpoint |
  | --- | ---: | ---: |
  | Real | 1.23529094008570 | 1.23529094008580 |
  | Imaginary | −0.11471374758470 | −0.11471374758455 |

- [FirstSampleAnalytic.lean](FirstSampleAnalytic.lean) gives the exact off-line Riemann–Siegel identity. The sample satisfies \(691008^2\le t/(2\pi)<691009^2\). The identity uses two sums of 691,008 terms and two shifted contour integrals. It also proves an unconditional \(2\cdot10^{-15}\) Euler–Maclaurin error bound for \(L(s_0)\) with a center requiring \(10^{20}-1\) summands.
- Both modules passed target-module kernel replay under Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All 11 audited theorems use `propext`, `Classical.choice`, and `Quot.sound` only. No RH or GRH hypothesis enters. The Riemann–Siegel and Euler–Maclaurin results and the Enclosure library come from the pinned Mercuri–Mehta project. [Replay log](FIRST_SAMPLE_NUCLEUS_REPLAY.log) · [Audit source](FirstSampleProofAudit.lean) · [Pinned upstream](https://github.com/smmercuri/zeta/tree/af5c233dc3916fb515e39cd8c3902b1c7615c2bf)

## First missing enclosure

The [Scout follow-up](FIRST_SAMPLE_SCOUT_CONTOUR.md) proves that truncating each shifted contour at \(|w|=6\) costs at most \(10^{-18}\) and gives a separate Sage enclosure from the short sums and quadrature. The full sample box still needs the Lean proof of the finite calculation.

`firstSampleBox_of_zetaSampleBox` proves that the following two intervals suffice for the original `firstSampleBox`.

| Component of \(\zeta(s_0)\) | Required lower endpoint | Required upper endpoint |
| --- | ---: | ---: |
| Real | 0.5875248674444 | 0.5875248674446 |
| Imaginary | 0.0983846425384 | 0.0983846425386 |

Sage on Nucleus returned the balls \(0.587524867444491388960367487591\pm6.53\cdot10^{-31}\) and \(0.098384642538468549716169943764\pm8.25\cdot10^{-31}\), respectively. The Lean proof of those component bounds is open.

For the short-sum route, the first analytic obligation is a certified approximation to the pair of shifted contour integrals at the actual off-line real parts \(61/50\) and \(-11/50\). The pinned first-order analytic estimate is on the critical line. The precise first budget in `firstSampleBox_of_rs_enclosures` is

```lean
‖eulerThree s₀ * (rsTail s₀ rsN - correction)‖ ≤ (1 / (2 * 10^11) : ℝ)
```

That theorem also requires a certified evaluation of the two finite sums together with the functional-equation factor and the correction. The two budgets suffice for the original box directly. The finer component bounds in `zetaSampleBox` are a separate sufficient target. FLINT's off-line implementation uses Arias de Reyna's Theorem 4.2. [Arias de Reyna](https://doi.org/10.1090/S0025-5718-2010-02380-4) · [FLINT remainder implementation](https://github.com/flintlib/flint/blob/main/src/acb_dirichlet/zeta_rs_bound.c)
