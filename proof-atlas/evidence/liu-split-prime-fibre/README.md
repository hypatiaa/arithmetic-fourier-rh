# The marked split-prime stabilizer and the same-image fibre

## Odd-prime freeness

`LiuSplitPrimeFreeness.lean` proves that a unit matrix over `ℤ_[p]` reducing to the identity has no nontrivial finite order for `p > 2`. The argument uses the finite geometric sum. For `U = I + pA`, its sum at exponent `q` is

`I + U + ⋯ + U^(q−1) = q I + p choose(q,2) A + p² B`.

For a prime `q ≠ p`, the sum reduces to the nonzero scalar `q I`. At `q = p`, oddness gives `p ∣ choose(p,2)`, so the sum is `p` times a matrix reducing to `I`. The determinant is nonzero in both cases. The adjugate cancels the geometric sum in its product with `U−I`. A nontrivial finite-order element would have a power of prime order in the same reduction kernel.

`LiuDefiniteFibre.lean` proves the compactness step with an explicit closed embedding of the discrete rational group and a compact set containing the stabilizer. It then applies the local theorem through an injective monoid homomorphism to the principal matrix group at one odd place. This is the abstract form of Lemma 6.1. [Liu, Lemma 6.1](https://arxiv.org/pdf/2611.38136v1#page=32)

## The middle projection and the orbit weight

`LiuMiddleBlock.lean` verifies that the full `X₀ ⊕ Ez` block of the product of upper block-triangular matrices is the product of the middle blocks. It checks conjugation by a middle basis change, integral lifts, and identity reduction for the extracted middle block and its inverse. `LiuGluedLevi.lean` extracts the distinguished `X₀` covector from the glued `z` row. The raw row defect is minus the definite covector defect divided by `π`. Its integrality supplies a `π`-divisible representative of the definite covector defect, giving the last-covector congruence used at the marked place over `N`.

The common residue gives a principal relative element in orbital coordinates, with level `J_L`. The corresponding standard-coordinate level is `J`. The middle-level comparison must land in `J_H`, which uses the old principal congruence places as well as the distinguished covector at `N`. One old odd split place suffices for torsion-freeness. The `J_H` comparison identifies the whole class.

`fibre_mass_of_bessel_factorization` starts with a `J_H` comparison, distinct double-coset representatives, the marked stabilizer condition, and a Bessel factorization of each relative element that fixes the basis. Lean derives equality of the right classes and identity of the rational Levi factors. The relative elements then lie in the intersection of the class unipotent group with the pointwise basis stabilizer, and the cutoff weights sum to at most one. The argument applies to infinite fibres. [Liu §8.2](https://arxiv.org/pdf/2611.38136v1#page=61) · [Liu §14.1](https://arxiv.org/pdf/2611.38136v1#page=146)

## Remaining application

The next Lean work is to instantiate these interfaces with Liu’s actual adelic groups, including the degree-one split completion, the closed discrete rational diagonal, and the middle-level comparison for the actual class representatives. At the conjugate marked place over `N`, the inverse-adjoint relation transports the integral middle block. For the orbit count, the typed fibre must also be attached to the normalized charts and cutoffs used in (35). The measured Poincaré identification and the subsequent moment estimates remain separate obligations.

## Verification

The four Liu modules and the finite divisor-product estimate compiled and kernel-replayed on Membrane against Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The middle-block module also passed a fresh replay. The 27 audited declarations use only standard axioms, with no RH or GRH assumptions.

| Lean source | SHA-256 | Build or axiom log |
| --- | --- | --- |
| `LiuSplitPrimeFreeness.lean` | `8da9249c461b70167e2ad61a01e241952fab29bce72e35a46cdb9b1714eb3f15` | `split1.build.log` |
| `LiuDefiniteFibre.lean` | `55134b2421231882ac540db60955d7a2b1148f1cae5fc353a3eace0be699b277` | `definite2.build.log` |
| `LiuGluedLevi.lean` | `940f582618020606c7d6a9c8959a9e3e1364203095772bf0e7bc8b6f63fd673d` | `glue2.build.log` |
| `LiuMiddleBlock.lean` | `636b4f8c7289abcc59e04a92036274a364167e20640f082cfec04cd8c5fb7cd8` | `liu-middle-block-final.axioms.log` |
| [`SmallDivisorProduct.lean`](../../square-root-cancellation/averaged-mobius/SmallDivisorProduct.lean) | `3635948047ac85342f78f60a5f87bcfa85f9c8c86192780b7ee745e04eddc086` | [`small3.build.log`](../../square-root-cancellation/averaged-mobius/small3.build.log) |

The [signed averaged Möbius band](../../square-root-cancellation/averaged-mobius/AVERAGED_MOBIUS_BAND.md) and [retained Farey obstruction](../../square-root-cancellation/averaged-mobius/FareyGramObstruction.md) pursue the independent cancellation question.

The earlier column and fibre declarations have their own [top-covector audit](top1.build.log) and [orbit-fibre audit](fibre2.build.log), with corresponding kernel logs.

To replay against the pinned Mathlib, compile [LiuIntegralRigidity.lean](../liu-witt-coordinates/LiuIntegralRigidity.lean) and [LiuWittReadout.lean](../liu-witt-coordinates/LiuWittReadout.lean) first. Then compile LiuOrbitFibre and LiuSplitPrimeFreeness before LiuDefiniteFibre. LiuTopCovectors and LiuGluedLevi use the Witt sources. LiuMiddleBlock builds directly against Mathlib.
