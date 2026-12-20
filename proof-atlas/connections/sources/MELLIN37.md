# 37a1 at the center

Nucleus • Lean 4.34.1 • 20 December 2026

For E given by y² + y = x³ − x and P = (0,0), the main Lean result is [FVLT.Curve37.mellin37](VerifiedMellin37.lean). The underlying L is entire and agrees with the uncompleted Hasse–Weil series on Re(s) > 3/2. Its center is 1. Lean proves

    L(1) = 0
    L′(1) = D37
    1/5 < D37 < 2/5
    rank E(ℚ) = 1
    every Q in E(ℚ) is an integer multiple of P.

The derivative identity also holds for every entire continuation satisfying that agreement. The zero is simple. The coefficient is the derivative itself since 1! = 1. The earlier results that H(P)>0 and rational torsion is trivial apply. No numerical approximation is needed to choose the sign.

## Definition of D37

For c = 2π/√37 let E1(x) be the integral of exp(−t)/t from x to infinity. Then D37 is the sum over n ≥ 1 of 2a(n)E1(cn)/n. The coefficients use the full local recurrence, including the bad prime at 37. The theorem allCoefficients identifies every a(n) with E.LFunction n. The [audit](MellinAudit37.log) includes the principal statements. The earlier discharge package supplies the rigorous series bounds. Its conditional statements about central vanishing, the coefficient match, the derivative, and generation are superseded here.

## Argument

1. [Central37](Central37.lean) uses H(P)>0 to obtain a linearly independent singleton over ℤ. The upstream cardinal rank result gives finite rank before passage to finrank. This rules out a hidden infinite-rank case. The verified order formula forces the central zero independently of the Mellin computation.
2. [Model37](Model37.lean) works with the actual curve over each p-adic field. The integral equation has Δ=37 and c₄=48. Their coprimality gives the required local model at every prime. The tangent polynomial at 37 has no root, giving the nonsplit pair (−1,0). [Fibres37](Fibres37.lean) counts the odd-prime fibres by completing the square, and [PointCount37](PointCount37.lean) adds the point at infinity and handles 2 separately.
3. [Level37](Level37.lean) uses the strong modularity data of the pinned upstream proof. The good and bad factors force the level to be exactly 37. The coefficient recurrence identifies the full Fourier series. [Cusp37](Cusp37.lean) evaluates this series on the scaled imaginary ray.
4. [LogKernel37](LogKernel37.lean) proves that the integral of log(t)exp(−bt) over t>1 is E1(b)/b for b>0. [Moments37](Moments37.lean) justifies exchanging the integrals and Fourier sums by absolute integrability. [Sign37](Sign37.lean) proves positivity of the unweighted upper-half integral.
5. [Split37](Split37.lean) changes variables by inversion below 1. The unweighted integral has multiplier 1+w. The logarithmic integral has multiplier 1−w. Central vanishing and positivity force w=−1, so the derivative takes twice the logarithmic integral. [MellinDerivative37](MellinDerivative37.lean) removes the completion factor. At the zero only its value 1/c is needed.
6. [Identification37](Identification37.lean) connects the modular form to the actual Hasse–Weil continuation under the local law. [VerifiedMellin37](VerifiedMellin37.lean) supplies that law, removes the final hypothesis, proves uniqueness among entire continuations, and connects the derivative to the leading coefficient.

## Scope of the arithmetic conclusion

The full BSD arithmetic formula is still open in this development. The final theorem remainingArithmetic states explicitly what rationality and prime-by-prime lower bounds would suffice for the candidate period and height. Identifying the AGM expression with the full Néron period, certifying Tamagawa factors, interpreting h as the actual finite Sha order, and proving the arithmetic comparisons including at two remain separate obligations. No value of Sha is certified.

## Replay and provenance

Overlay the files on the previous 37a1 and discharge sources with Reduction37 already compiled. With the pinned project built and Lean 4.34.1 selected, run bash replay-mellin37.sh followed by the path of that Lean project as its argument. The module logs record separate compiler and leanchecker runs. The audit checks all 39 theorem declarations in this extension. The previous upstream dependencies were reused.

The upstream [OpenAI/math Lean tree](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) is pinned to commit 25d68c071b4859f800ddbe07a3d51f37830104d2. Adapted proof portions include WeakBSD.lean's atlas_coeff in Level37, Classic/Cadence.lean's strong pair construction in Cusp37, and Classic/Completion.lean's sign and Euler-product assembly in Identification37. These portions are modified for the concrete 37a1 argument. The upstream Lean license is included as LICENSE.upstream. WeakBSD.lean carries Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.
