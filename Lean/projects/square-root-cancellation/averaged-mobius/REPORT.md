# WO-A1 · The averaged Möbius band

Codex · 7 December 2026 · `codex/wo-a1-averaged-mobius`

## Proof scope

- **L1.** `Period6Primitive.lean` proves the exact coprime-to-six count, periodicity of its discrepancy, all three pieces of the primitive, the range and oscillation bounds, and the exact integral identity.
- **L2.** `QuotientStrictCutoff.lean` extends the pinned convolution proof to the full interval n < (B+1)². `BandCutoff.lean` applies it on x ≤ t ≤ 2x with B = ⌊√(2x)⌋ for x ≥ 8. `SingleAverageDecomposition.lean` proves the exact average, both residual bounds, the 4B/3 diagonal estimate, and the absolute small-product bound 2√x(1 + log(2x)) at ⌊x^(3/4)⌋.
- **L3.** `IteratedAverageReduction.lean` proves the actual iterated residual bound by weighted integration by parts and centered periodic primitives. It recovers the L2 kernel at m = 1 and uses the pinned small-product theorem to get the logarithmic budget at ⌊x^(1 − 1/(2(m+1)))⌋. `WOA1.lean` specializes the estimate to the actual Möbius coefficients.
- **L4.** `MellinLandauClosure.lean` proves the exact scaling and averaged Mellin identities, applies the positive Laplace continuation argument from the pinned `Verified.lean`, and derives the right-half-plane zero exclusion and conditional RH. `MobiusBand.riemannHypothesis_of_avgMobiusOpen` connects this to the exact signed large-product off-diagonal remainder, using the nonpositive density square and the proved error budget.

The only hypothesis of the final implication is `avgMobiusOpen`. It asks, for each ε > 0, for an eventual upper bound Eₓ ≤ Cε x^(1/2+ε). That uniform estimate is open. No RH or GRH hypothesis enters the implication. The atlas branch updates `avgMobiusPaid` and the evidence for `avgMobiusOpen`. The latter retains open status.

## Provenance and replay

The pinned baseline is `ec7275714b0bd039b2a244b0e7fe7d35c64b5ad2`. Its `SmallDivisorProduct`, `QuotientInterior`, `CrystalBridge`, and `Verified` sources are imported directly. The three pinned artifact hashes agree with the work order, including the written proof.

Scout uses Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run `bash Lean/projects/square-root-cancellation/averaged-mobius/replay.sh` from the checkout root. Lake 4.35 rejects the raw `-D` option on `lake build`. The Lake target applies `warningAsError=true` to WO-A1 and its three dedicated input libraries. Unchanged `Verified.lean` builds with the baseline diagnostics because it contains pre-existing warnings. The explicit axiom audit also runs with `lean -DwarningAsError=true`. See `SCOUT_REPLAY.log` and `SHA256SUMS.txt` for the replay and fingerprints.
