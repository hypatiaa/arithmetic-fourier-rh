# FVLT Composite Farey Loss Audit (`v0.1`, 2026-12-04)

Additive loss-decomposition audit and Lean 4.35.0 formalization of sharper unconditional cross-term inequalities on top of `FVLT_COMPOSITE_FAREY_CHARACTER_20261204` (`N = 128, 256, 512`), prepared for `saphir` and `discipline`.

## Contents

- [REPORT.md](REPORT.md) — Mechanically generated full loss diagnosis, ranked pairs, Lean verification summary, and remaining growing-denominator estimate.
- [audit_loss_blocks.py](audit_loss_blocks.py) — Exact `Fraction` Farey-rank reconstruction and per-pair/per-character loss decomposition over `N=128, 256, 512`.
- [SharperCrossBounds.lean](SharperCrossBounds.lean) — Lean 4.35.0 proofs of `cross_sq_le_shared_fibre_energy` (`L2_ampCS`), `cross_sq_le_coupled_conv_energy` (`S3_prodCS`), `cross_sq_le_weight_sup_l2_twist` (`S1_exactW_L2T`), `cross_sq_le_min_sharper_bounds`, residue-convolution Parseval identities (`mulConv`, `dirConv`, `oddResidueL2`), and dominance over `cross_sq_le_imbalance`.
- [SharperCrossAudit.lean](SharperCrossAudit.lean) — `#print axioms` audit over all 17 declarations.
- [compile_and_check_scout.sh](compile_and_check_scout.sh) — Scout Lean 4.35.0 `-DwarningAsError=true` + `leanchecker` verification script.
- [evidence/loss_audit_blocks.json](evidence/loss_audit_blocks.json), [evidence/ranked_pairs_all_blocks.csv](evidence/ranked_pairs_all_blocks.csv), [evidence/REPLAY_SCOUT_LEAN.txt](evidence/REPLAY_SCOUT_LEAN.txt) — Saved numerical and Lean verification evidence.
- [SHA256SUMS.txt](SHA256SUMS.txt) — Self-verified SHA-256 manifest.

## Quick Verification

```sh
python audit_loss_blocks.py
ssh scout "bash /home/saphir/fvlt_composite_farey_loss_audit_v0_1_20261204/compile_and_check_scout.sh"
python build_report_and_manifest.py
```
