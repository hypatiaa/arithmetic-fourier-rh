# Averaged Möbius band and Farey Gram obstruction

## WO-A1 · Averaged Möbius band

Lean proves the exact dyadic average, the one-average and iterated small-product bounds, and the Mellin–Landau implication from the one-sided large-product remainder estimate to RH. The uniform signed remainder estimate remains open. No RH or GRH premise enters the implication.

[Lean implication](WOA1.lean) · [Exact remainder and estimate](SingleAverageDecomposition.lean) · [Scout replay](SCOUT_REPLAY.log) · [WO-A1 report](REPORT.md) · [Vision review](https://github.com/hypatiaa/idea-catalog/issues/82#issuecomment-7475066455)

## WO-A2 · Farey Gram obstruction

Lean constructs bounded squarefree coefficients with exact floor-weighted sum one and cubic retained Farey energy. The construction shows that the floor identity alone cannot supply the desired bound. The corresponding estimates for the actual Möbius coefficients remain open.

[Lean obstruction](FareyGramObstruction.lean) · [Scout replay](WO_A2_SCOUT_REPLAY.log) · [WO-A2 report](WO_A2_REPORT.md) · [Vision handoff](https://github.com/hypatiaa/idea-catalog/issues/82#issuecomment-7475298435)

## Reproduction

From the repository root, run `lake build WOA1 WOA2` on Lean 4.35.0 with the checked-in Mathlib pin. `replay.sh` and `replay-wo-a2.sh` run the corresponding strict builds, explicit axiom queries, and independent kernel checks. The checked-out `Verified.lean` is the pinned dependency used by WO-A1 and retains its baseline compiler diagnostics.

`SHA256SUMS.txt` and `WO_A2_SHA256SUMS.txt` are the original review-branch manifests for commits `47617ed` and `01179ed`. Each records its own branch’s Lake file and atlas HTML. Use `PUBLISHED_SHA256SUMS.txt` from the repository root for this combined publication. The individual Lean and replay files retain their reviewed bytes.
