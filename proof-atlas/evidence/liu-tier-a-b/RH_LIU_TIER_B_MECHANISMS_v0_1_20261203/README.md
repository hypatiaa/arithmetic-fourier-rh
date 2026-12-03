# RH_LIU_TIER_B_MECHANISMS_v0_1_20261203

Additive release reducing Tier B mechanisms (`§20.3.3`, `Prop 22.1`, `§38.3 RT1`, `§44.1`, and `GramPairing`) in Lean `4.35.0` and running exact `fvlt-fourier v0.10.2` finite-model stress tests (`GramPairing`, `SplitIwahori`, `GarciaPhaseTorus`, `DualFock`), authorized by `saphir` with Astra (`fvlt-fourier v0.10.2`), Sol (`LiuCompletionSupport.lean`, `LiuClearingMatrix.lean`), and Vision (`vision`).

## Contents

- [REPORT.md](REPORT.md): Full summary of the `6` Lean `4.35.0` reductions, `30` exact `v0.10.2` probes, and remaining open Tier B mathematical inputs.
- [LiuTierBMechanisms.lean](LiuTierBMechanisms.lean): Lean `4.35.0` formalization of `hecke_product_colength_bound`, `clear_submodule_via_ambient_smith`, `rt1_period_ratio_bounds`, `first_arrow_injective_of_perturbation`, `gc2_from_gc1_and_nonzero_u`, and `gram_pairing_separation_iff`.
- [evidence/tier_b_probes.json](evidence/tier_b_probes.json): `30`-probe output from `fvlt-fourier v0.10.2` on `nucleus`.
- [run_tier_b_probes.py](run_tier_b_probes.py): Script running the `30` `v0.10.2` probes (`gram_pairing`, `split_iwahori`, `garcia_torus`, `dual_fock`).
- [summarize_probes.py](summarize_probes.py): Summary extractor for `evidence/tier_b_probes.json`.
- [replay.py](replay.py): `26`-module Lean `4.35.0` source replay and axiom audit script.
- [REPLAY.txt](REPLAY.txt): Verified `nucleus` replay log (`26` `Kernel replay PASS`, `Axiom audit PASS 6`).
- [verify_release.py](verify_release.py): Manifest/concordance verifier (`34` hashes) and `7`-release upstream immutability checker.
- [SHA256SUMS.txt](SHA256SUMS.txt): Release checksum manifest (verify with `python verify_release.py`).
