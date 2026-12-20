# Sha of 37a1 in Lean

For E given by y² + y = x³ − x over ℚ, the actual Tate–Shafarevich group is finite and its natural cardinality h is positive. **The value of h is open in this Lean development.**

## What was checked

[Sha37](Sha37.lean) applies WeierstrassCurve.Affine.Rat.finite_tateShafarevich from [OpenAI/math](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean) to the same E as ArithmeticFactors37. Sha is the subgroup of continuous first Galois cohomology killed by every infinite and finite restriction. Finiteness ensures that Nat.card is positive here. The statement h = 1 is equivalent to that subgroup being zero.

[ShaDescent37](ShaDescent37.lean) shows that for each prime p, p divides h exactly when there is a nonzero class killed by p. Hence any counterexample to triviality supplies a prime-order class.

[Kummer37](Kummer37.lean) uses the unique generator coordinate proved for P = (0,0). The multiples 0 through (p−1) of P are distinct and exhaustive modulo pE(ℚ) for every positive p. Consequently an additive map δ out of E(ℚ) with kernel pE(ℚ) has image of order p.

[Descent37](Descent37.lean) counts a proposed finite descent group S with maps E(ℚ) → S → Sha. If the first kernel is pE(ℚ) and the second kernel is the first image, then |S| = p times the order of the second image. If every class killed by p lifts, a class of order p forces p² to divide |S|.

## What would finish the argument

* A SmallDescent certificate supplies those maps and proofs with |S| < p². Such certificates for all primes imply h = 1. Given an independently proved bound h ≤ B, primes through B suffice. No explicit B or Selmer certificate has been proved here. At 2 the concrete target is a finite group with the stated maps and fewer than four elements. This alone would exclude only the prime 2.
* In the period and height conventions of ArithmeticFactors37, the normalized real quotient Q satisfies 0 < Q < 2 for an entire continuation agreeing with the Hasse–Weil series. Proving h ≤ Q would suffice for h = 1. Proving Q = h k with k a natural number would give h = 1 and the complex leading coefficient formula. Both comparisons remain open. Substituting a numerical estimate for Q or assuming BSD would give no independent proof.

## Replay scope

Nucleus, Lean 4.34.1, mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The pinned upstream build reused previous dependencies. Lake warned about local changes to ancillary packages. The extracted OAI import closure has 4,946 source modules with only Mathlib and Lean as external import roots. See upstream.txt for the build and replay record. The kernel checker targeted the Comparator module and each of the four extension modules. The audit lists the upstream theorem and 18 new results. This was not a fresh replay of every dependency.

Overlay these files on the earlier 37a1 sources with ArithmeticFactors37.olean present. Run bash replay-sha37.sh /absolute/path/to/built/lean/project with the pinned OAI sources available. The extension uses trust zero, warnings as errors, and autoImplicit disabled. See [the audit](ShaAudit37.log) for the exact hypotheses.
