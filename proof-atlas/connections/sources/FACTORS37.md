# Real period and finite component factors of 37a1

Nucleus • 20 December 2026 • Lean 4.34.1

For the curve y² + y = x³ − x and P = (0,0), this extension of VerifiedMellin37 proves the following statements. See the [declaration audit](FactorAudit37.log) and [combined arithmetic result](ArithmeticFactors37.lean).

* The given Weierstrass equation is minimal at every finite prime in Mathlib's IsMinimal predicate.
* Every finite Tamagawa number is 1, including at 37. Their product is 1.
* For the full real period defined by integrating the absolute minimal differential over the real branches, Ω = 2π/AGM(√(r₃−r₁), √(r₃−r₂)) > 4. Here r₁ < r₂ < r₃ are the roots of 4x³−4x+1.
* The torsion subgroup has order 1. Each rational point has a unique integer coordinate in the generator P. In the height convention from the preceding package, the determinant of the rank-one height pairing is H(P).
* For every entire continuation with the specified agreement on the convergent half-plane, the quotient of the leading coefficient by the arithmetic factors other than Sha is strictly between 0 and 2.

## The finite places

[Index37](Index37.lean) proves minimality from the earlier integral model and the valuation change law. [Smooth37](Smooth37.lean) handles the exceptional place. The unique singular affine residue class at 37 is (5,18). Substituting x = 5+37u and y = 18+37v in y²+y−x³+x gives

    37 (6 + 37(v²+v−2u−15u²−37u³)).

A lift would force 6 = 0 in the field with 37 elements. Hence no integral point lands in that class. At every other prime the discriminant is a unit. [Projective37](Projective37.lean) constructs a representative with a unit coordinate for each affine p-adic solution and proves its reduction nonsingular. When the affine coordinates are nonintegral, the reduction is [0:1:0].

The development defines E₀ by the nonsingular-reduction criterion on the actual p-adic point group, with infinity included. It proves the criterion for every point, so the subgroup is the full group. The local number is the AddSubgroup index [E(ℚₚ):E₀(ℚₚ)]. This is the index definition, without constructing a separate group scheme.

## The real place

The form in this model is dx/(2y+1). [Neron37](Neron37.lean) defines the full integral in affine x coordinates by summing the absolute reciprocal of the Weierstrass polynomial's y derivative over the actual y solutions. The three vertical tangencies are isolated and assigned zero density. The single point at infinity is outside the affine chart. This is an explicit coordinate definition of the real period. The package does not develop an abstract Néron-model measure or a general comparison theorem for arbitrary curves.

[Differential37](Differential37.lean) identifies the two branches above each open interval where 4x³−4x+1 is positive. [Components37](Components37.lean) evaluates the bounded oval and the unbounded branch pair separately. With a = √(r₃−r₁), b = √(r₃−r₂), each component contributes twice

    J(a,b) = ∫ from 0 to ∞ of dt / √((t²+a²)(t²+b²)).

[Gauss37](Gauss37.lean) establishes integrability and diagonal bounds. [Landen37](Landen37.lean) proves the change of variable u = (t−ab/t)/2 preserves J under the geometric and arithmetic mean iteration. [AgmLimit37](AgmLimit37.lean) takes the limit using Mathlib's AGM sequences. Each component contributes π/AGM(a,b), so the full period includes exactly two components. The proof also establishes integrability of the full fibre density.

## Remaining arithmetic comparison

With t the actual rational torsion order, R the generator pairing determinant, T the product of finite indices, and C the real part of the leading coefficient, the checked quotient is

    Q = C t² / (Ω R T) = D37 / (omega37 H(P)),     0 < Q < 2.

The theorem finishIfMultiple says that if h is a positive integer and Q = h k for a natural number k, then h = 1 and the complex leading coefficient equals Ω R h T / t². This is conditional. To conclude BSD, bind h to the cardinality of the actual finite Tate–Shafarevich group and prove that integral-multiple statement. The earlier rationality and prime-by-prime comparison route, including at 2, is sufficient. No order of Sha is established by this package.

## Reproduction

Overlay the extension on the earlier 37a1 sources with VerifiedMellin37 compiled. Pass the pinned built Lean project directory to bash replay-factors37.sh. The compiler ran with trust zero, autoImplicit disabled, and warnings as errors, with leanchecker replay for each new module. The upstream build and earlier verified dependencies were reused. The extension contains ten proof modules and an aggregate declaration audit.
