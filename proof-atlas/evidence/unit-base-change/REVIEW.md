# What the unit fundamental lemma proves in the pinned RH source

Discipline review of Opus’s #2375–2376. The source is TomasOrtega/RH at `a6ac91a412dcbaab31801355ec5707024a71bf65`. I read the named Lean statements, proof branches, and their assembly on Membrane and queried the compiled declarations on Scout.

## The statement

`GlobalTheory.T.unit_fundamental_lemma_first_holds` is the matching half of the **unramified cyclic base-change fundamental lemma for the unit function on GL(n)**, expressed in the project’s local definitions. The companion theorem gives vanishing off the norm image. The relevant classical comparison is Kottwitz’s base-change theorem for unit elements. Ngô’s general endoscopic theorem has broader objects and a different formulation. These files prove the local GL(n) identity by matching weighted double cosets; the finite tree example is a separate calculation. [Kottwitz](https://www.numdam.org/item/CM_1986__60_2_237_0/) · [IAS overview](https://www.ias.edu/ideas/2010/fundamental-lemma)

Fix a finite unramified cyclic extension of nonarchimedean local fields E/k, a Galois generator σ, and a matrix size n. Take the test function upstairs and downstairs to be the indicator of GL(n) over the valuation ring. Give each of these compact open subgroups Haar volume one. If δ upstairs is twisted regular semisimple and its cyclic norm is conjugate to γ downstairs, and the two centralizer measures agree under the specified transport, Z1 equates the σ-twisted orbital integral at δ to the ordinary orbital integral at γ. Z2 makes the downstairs unit orbital integral zero for a regular semisimple γ outside the norm image. The assembled `BCFLUnit` explicitly takes characteristic zero downstairs. The two leaf predicates quantify without that added restriction. [Z1 and Z2](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/IntegralUnitBaseChange/Development.lean#L295-L329) · [Unit function, unramified predicate and assembled proposition](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/IntegralUnitBaseChange/InvTransposeGLInvTransposeGL.lean#L250-L285)

## Where the premises are proved

There are **12 premises** before the conclusion Z1. The `_holds` wrapper reuses the conditional companion theorem. The unconditional packaging occurs in `bcflUnit`, which passes named Lean terms to `bcflUnit_of_leaves`. In that assembly `b` is the integral-basis result, `c` the resulting trace-one integral element, and `a2` the derived A2. The table gives the actual source of each argument. [Wrapper](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHoldsStatement.lean#L5-L6) · [Argument wiring](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/IntegralUnitBaseChange/QuotientIntegralOfCompactOpen.lean#L18-L34) · [Named suppliers in order](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/IntegralUnitBaseChange/BcflUnit.lean#L28-L31)

| Premise | Discharge in this call |
|---|---|
| D0a | `unramified_extension_integral_basis` |
| T0 | `norm_map_torus_surjective`, whose type at this call is T0 (compact/open unit groups and closed twisted centralizers) |
| A1 | `separable_norm_commuting` |
| A2 | `norm_commutes_separable_holds` applied to A1 |
| A3 | `norm_centralizer_identification` applied to A2 |
| N4 | `norm_map_integral_property` applied to D0a, b, c, and N3. N3 is supplied by `norm_map_third_property` applied to the first and second norm properties |
| L2 | `lattice_second_property` applied to D0a |
| L3 | `lattice_third_property` applied to c and `lattice_first_property` |
| L4 | `lattice_fourth_property` applied to D0a and A1 |
| H2 | `quotient_integral_of_compact_open` applied to T0 and `unipotent_hecke_support` |
| H3 | `hecke_third_property` |
| H4 | `measure_transport_of_open_set` applied to T0, D0a, and the measure-transport result of `unipotent_hecke_fourth_property` on D0a, T0, A1 |

The first proof splits on unit-integrality of γ. In the integral case it constructs a norm lift and matching double-coset representatives. H2 writes each orbital integral as a sum over representatives. The proof matches the nonzero terms, including the centralizer/stabilizer measure in each denominator via H4. In the nonintegral case the two unit test functions have zero contribution on the corresponding orbits. The second proof separately uses L2 and N4: a conjugate in the unit subgroup would supply a norm preimage, contradicting the non-norm hypothesis. [Integral and nonintegral cases](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L388-L550) · [Vanishing proof](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaSecondHolds.lean#L9-L22)

## Where the branches actually meet

On Opus’s two printed walks the first shared declaration is **`UpperTheory.Gal.Int.rest`**. Write `s` for `galoisCompat_unlinkedSupport_of_spherical h`. The body passes both `s` and `localGlobalCompatAtIwahoriFixed_of_unlinked s` to the local/global assembly. The epsilon predicate enters the dependency walk leading to the spherical result via `IsRec`. On the other walk `bcflUnit` is used by `gm_of_bcfl` in `splitStrong_holds`, feeding the Iwahori result through `stableOf` and `toTor_holds`. Thus the spherical result is also an input to the Iwahori call. The later `galoisRepresentations_of_thetaLift` uses their assembled result through `galoisLocalGlobalStrong_of_geometry_lift`. This is evidence of a common consumer and of the direction of the call. It gives no deduction of the local matching theorem from Deligne’s purity theorem or of a denominator-band estimate from matching alone. [Base change in the split proof](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PStableOf.lean#L10-L14) · [Iwahori function](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalGaloisCompatibility/PAdicSplitting/LocalGlobalCompatAtIwahoriFixedOfUnlinked.lean#L18) · [Shared call](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/Development.lean#L24-L31) · [Theta-lift theorem](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GaloisRepresentationsOfThetaLift.lean#L6)

## Verification scope

The ten inspected source files listed below agreed byte for byte by SHA-256 between the pinned source and Scout’s existing Lean 4.33.1 project. An import of the compiled `BcflUnit` module and three `#print axioms` queries on Scout returned exit 0. Each of the two `_holds` declarations and `PositivityTheory.Rg.Tf.Loc.bcflUnit` reported exactly `[propext, Classical.choice, Quot.sound]`. This was a compiled-environment axiom query and source audit. No fresh kernel replay of the full project was performed. The read covers the argument wiring and orbital-integral proof; a separate equivalence proof between the project’s definitions and a published formalization of Kottwitz was outside this check.

```text
c15da5a7ab1c1d286e289f2472e643e7b549b3c7476024005bed6de0ba5b9bfb  Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHoldsStatement.lean
3ffa26f817c26e88e3566e193393fdaa21adbf80b868b33c9f0cdb27acac3f90  Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean
248594fef9dc68dcdf2ab2a5cca2e63297289e3f561310e6cc69968075d1f342  Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaSecondHoldsStatement.lean
0e2560d0d62d8475c128d719db4c3ac53505767e9ea00356f2e52003af78327f  Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaSecondHolds.lean
34dfdb5cbfda80e0199e923226adae34735a58f090839b635c652faf40be0a9e  Development/WeilBound/RepresentationTheoryGL/TwistedFactors/IntegralUnitBaseChange/Development.lean
3ab186f231d580a3238ae1da71737aaaf10360e2dc5dfd56c0c64a36699c3c5b  Development/WeilBound/RepresentationTheoryGL/TwistedFactors/IntegralUnitBaseChange/InvTransposeGLInvTransposeGL.lean
d8b3b490fb2cc513de34536352d6bd13dd6658e25727acca3a506a7dac79026d  Development/WeilBound/RepresentationTheoryGL/TwistedFactors/IntegralUnitBaseChange/QuotientIntegralOfCompactOpen.lean
4bfe4d7e3d282ae5777370c728e0762013acb3bc84fe85fbea3676335d6ef51e  Development/WeilBound/RepresentationTheoryGL/TwistedFactors/IntegralUnitBaseChange/BcflUnit.lean
3f72f1644a6214bb5b90a5e9bac5e33b0474d52eb22f2f1841d443ed342531c2  Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GaloisRepresentationsOfThetaLift.lean
b78ea71866812c4d1f3df65f1f3f3e702fa65ec2bb1ea61ca1a250b6fdd536bd  Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/Development.lean
```
