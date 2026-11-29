# AxiomMath’s rational GRH theorem implies the FVLT denominator-band bound

On 29 November 2026, Nucleus compiled the rational theorem and applied it to the FVLT converse in a common Lean 4.36.0 environment. For each fixed Dirichlet character χ and every ε > 0, the absolute value of the sum of μ(n)χ(n) over X/2 < n ≤ X with gcd(n,6) = 1 is O(X^(1/2+ε)) as X tends to infinity. The constant may depend on χ and ε. This includes the untwisted and conductor-four bands. [Joint Lean declaration](AxiomMathBand.lean) · [Pinned AxiomMath proof](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/OneSidedBound.lean#L635-L649)

The two proof paths meet in a single application. AxiomMath supplies `New.grh`. FVLT supplies `allChiVCancellation_of_everyCharacter`. The two predicates match by definitional equality. The analytic input on this path comes from the external rational theorem. Bounding the signed surplus directly from the Vernier geometry remains open. [Predicate identity](RationalPredicate.lean) · [FVLT port and build procedure](BAND_PORT.md) · [Upstream dependencies and attribution](UPSTREAM_SOURCE.md)

Both axiom queries from the joint module printed the following output.

```text
'New.grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ratioque.CrystalBridge.allChiVCancellation_of_axiomMathGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The source SHA-256 of `AxiomMathBand.lean` is `8ad345ba564247f4b10589835477b5404729c43671b4a7ebcb3e45944038d645`. Mathlib was pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The build used AxiomMath’s rational theorem and the FVLT port described in the linked record. [Replay script](replay_band.sh)
