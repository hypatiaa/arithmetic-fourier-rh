# Liu Tier A Lean adapters

Membrane replayed all 25 targets successfully. The axiom audit covered 35 declarations in the two extended modules and found only standard Lean axioms. [Combined replay](MEMBRANE_REPLAY.txt) · [Base build](MEMBRANE_BASE_REPLAY.txt)

The package integrates 23 inherited replay targets and two extended modules. The seven inherited prerequisite modules are included under `upstream/`. `UPSTREAM.json` pins the 30 original sources. `replay.py` assembles the checked fragments into `LiuCompletionSupport.lean` and `LiuClearingMatrix.lean` and runs Lean 4.35.0 against Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the pinned `Verified.olean`.

## Proposition 7.10

`conjugatedLift` applies the complex coefficient automorphism to each output coordinate of the lift. Its scalar law uses the conjugated scalar. The rational clearing scalar passes through that action and the archimedean norm bound follows. Given the place's row conditions and their common implication for the allowed twists, `localClearing_of_rows` constructs one matrix that works for every twist. The normalization keeps that matrix and `TupleClearing` records the determinant valuation bound and the budget for the prime charges over every finite subset. [Semilinear adapter](LiuSemilinearAdapter.lean) · [Row-clearing adapter](LiuRowGaugeAdapter.lean) · [Prime charges](LiuPrimeWeights.lean)

## Proposition 5.2

`proposition5_2_on_tuple` retains the independent tuple and extends it by vectors from the prescribed spanning set. Every comparison lift uses that same completion. The mixed Gram matrix uses the two clearing matrices associated with a place and its conjugate and the same twist at both places. The coefficient automorphism, its conjugate on the other list, and the transported metric give the mixed archimedean determinant. The common reference basis cancels the change-of-basis factor in the determinant ratio. [Tuple adapter](LiuTupleCompletionAdapter.lean) · [Transported Gram identity](LiuMixedArchEmbedding.lean)

`prop23_product_inequality` derives the product-formula lower bound from the nonzero determinant, the two height certificates, and the local and archimedean bounds. The outer adapter then applies the §45 short-vector inequality. The older scalar theorem names remain available in the inherited sources. [Mixed Gram product formula](LiuMixedGramProduct.lean)

## Remaining arithmetic input

The new theorems use explicit arithmetic premises. The uniform automorphic construction still has to supply the marked lifts, coefficient-place gauges, mixed determinant bounds, height multipliers, and weighted product formula on the specified determinant for Liu's datum. In particular, `hMeasurements` asks for this information on the very completion obtained from the tuple. Neither adapter assumes RH or GRH.

## Replay

Set `MATHLIB_PACKAGES` to a built package cache at the pinned revision and `VERIFIED_BUILD` to the directory containing the pinned `Verified.olean`. Run `python replay.py` in the package directory. The default builds in `build/`, which must be empty or absent for a from-source run. Use `--build-dir` to select a different directory. `--phase sources` regenerates the two assembled Lean sources without invoking Lean.
