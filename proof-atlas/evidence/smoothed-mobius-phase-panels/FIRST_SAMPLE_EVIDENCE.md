# Replaying the first-sample chain

Scout checked both complete short-sum disks and replayed `firstSampleBox_certified` with its exported imports. This certifies one point. [Final point certificate and replay](FIRST_SAMPLE_SCOUT_SHORTSUM.md)


Scout replay checks the complex functional-equation factor and both 1,537-node contour grids. The grid-stage replay reduces the first sample box to the direct and reflected short-sum disks. The earlier paired replay checked the two-term prefixes. It uses Lean 4.35.0 and [Mercuri–Mehta’s zeta project](https://github.com/smmercuri/zeta/tree/af5c233dc3916fb515e39cd8c3902b1c7615c2bf), pinned with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

[Both grids and the two-input theorem](FIRST_SAMPLE_SCOUT_GRIDS.md) · [Scout grid replay](FIRST_SAMPLE_SCOUT_GRIDS.log) · [Earlier four-input reduction](FIRST_SAMPLE_SCOUT_FINITE.md) · [Scout finite replay](FIRST_SAMPLE_SCOUT_FINITE.log) · [Scout endpoint replay](FIRST_SAMPLE_SCOUT_ENDPOINT.log) · [Nucleus analytic replay](FIRST_SAMPLE_NUCLEUS_REPLAY.log)

`FIRST_SAMPLE_SCOUT_DERIVATIVE.log` records an earlier source revision of `FirstSampleDisk.lean` and `FirstSampleDerivative.lean`. The endpoint replay records the hashes of both current files and includes their derivative and contour results. The audit keeps the original receipts.
