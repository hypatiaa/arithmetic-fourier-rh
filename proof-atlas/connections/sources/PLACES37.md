# 37a1 · Two labels from local square classes

For y²+y=x³−x let K=ℚ(r) where r is the largest real root of 4r³−4r+1. Write t=2r and U=t²−3.

## Proved in Lean

* Principal37, CubicField37 and DiscField37 establish a totally real cubic field with power basis discriminant 148, absolute field discriminant at most 148 and norm of t equal to −2. The Minkowski argument gives a principal ideal ring.
* LocalDescent37, LocalValuation37 and LocalBranch37 handle infinity, affine points and branch values. At every finite place of K, AtPrime requires an order-compatible embedding of a p-adic field and the displayed local square identity. The witnesses may vary with the place. No place is omitted, including those over 2 and 37. These input equations imply square valuations.
* EvenPlaces37 and the GlobalUnits37 modules turn even valuations of a nonzero element into a unit times a square. Unit classes are covered by the eight products of −1, t−1 and U with binary exponents.
* RealPlaces37 imposes positivity at infinity or one common real x with the three component square equations, using the derivative at a branch. localToTwo (namespace FVLT.Curve37.Two) leaves only 1 and U modulo squares. The rational witnesses are infinity and (0,0). The theorem rationalRepresentative is about elements of K, with explicit hypotheses.
* KummerLift37 and its extensions construct a quotient S of cocycle and point pairs. The cocycle class belongs to the actual continuous-cohomology Sha and its double is the boundary of the point. Quotient by pairs (boundary R, 2R). Lean proves exactness of 0 → E(ℚ)/2E(ℚ) → S → Sha[2] → 0. In particular shaTwoZeroIff equates vanishing with surjectivity of the rational map into S.

## Open comparison

Construct CubicComparison on S. Give each class a nonzero cubic representative, derive both local predicates from local solubility, and prove that agreement modulo squares with a rational image identifies the class. No such construction is supplied here. The exact sequence alone does not identify S with the tested cubic square classes. zeroFromComparison and oddFromComparison require that input. Vanishing of Sha[2], oddness, triviality of Sha and the full arithmetic leading formula remain open in this development.

## Replay

Lean 4.34.1 on Nucleus. All 16 modules compiled with trust zero and passed leanchecker. NextAudit37 checked 75 theorem and lemma declarations with propext, Classical.choice and Quot.sound only. Existing upstream dependencies were reused, including OpenAI math at 25d68c071b4859f800ddbe07a3d51f37830104d2. This is a module replay, not a fresh upstream rebuild. Place these files beside the earlier sources and built dependencies through RealCover37 and ShaDescent37. Run bash replay-places37.sh with the upstream Lean project directory as its argument. Hashes cover source and receipt files. The aggregate audit is a declaration check, separate from the individual module replays.
