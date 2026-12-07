# WO-A2 · The Farey Gram obstruction

Codex · 7 December 2026 · `codex/wo-a2-farey-gram-obstruction`

Lean constructs an integer coefficient family on the squarefree indices in the quotient-one and quotient-two blocks. It proves unit coefficient bounds, verifies that the floor-weighted sum is exactly one, and proves a lower bound of cN³ for the full retained Farey energy at every sufficiently large N. The same family rules out an eventual upper bound with exponent 5/2 and any fixed constant.

## The four proof steps

- **O1.** The exact quotient-block identities and a square-divisibility count give s₁ ≥ 2s₂ + 1 and s₂ ≥ N/20 for N ≥ 1,000,000. The lower count charges multiples of 4 and 9, and controls the other odd square divisors by a telescoping reciprocal-square bound. The upper count for the second block excludes multiples of 4.
- **O2.** Select the first 2s₂ + 1 squarefree indices in the first block, via a sort and finite prefix. Put +1 there and −1 on all the squarefree indices of the second block. Lean verifies the support and reduces the weighted column sum to s₂(2U₁ − U₂) + U₁ for any column family.
- **O3.** On the central interval, 2U₁ − U₂ equals x − {2x} and has magnitude at least 1/4, including x = 1/2. The error U₁ has magnitude less than 1/2 at each reduced anchor. An explicit injection of primitive integer pairs gives total central-anchor weight at least N/147456 for N ≥ 192.
- **O4.** If s₂ ≥ 4, the squared mixed-column readout at every central reduced anchor is at least (s₂/8)². The weighted sum over the central anchors is a lower bound for the full retained sum, so the two linear counts give cubic growth. `fareyGramObstruction` assembles the proof, and `floorWitness_no_five_halves_bound` records the exponent obstruction.

The theorem concerns this manufactured coefficient family. The actual Möbius family still requires arithmetic control of the low-quotient directions and of the retained energy. The branch marks the floor-identity obstruction proved and leaves the atlas nodes `anchorGap` and `qRankOpen` open.

## Provenance and verification

Pinned source `proof-atlas/square-root-cancellation/averaged-mobius/FareyGramObstruction.md` at `ec7275714b0bd039b2a244b0e7fe7d35c64b5ad2`, SHA-256 `07002e35d9557566d56ec009cc652d1a1fa84dbac82a48a554b7f0b23d606c66`. The Lean proof uses the numerical bounds above from elementary counting. It uses no RH or GRH hypothesis.

From the checkout root, run `bash Lean/projects/square-root-cancellation/averaged-mobius/replay-wo-a2.sh` with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The Lake target sets `warningAsError = true` for WO-A2. See `WO_A2_SCOUT_REPLAY.log` and `WO_A2_SHA256SUMS.txt`.
