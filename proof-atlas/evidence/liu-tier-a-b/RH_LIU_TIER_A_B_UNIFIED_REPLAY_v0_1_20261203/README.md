# RH_LIU_TIER_A_B_UNIFIED_REPLAY_v0_1_20261203

Additive independent Nucleus replay receipt for Sol's `LIU_TIER_A_20261203` (`25` modules, `35` declarations) and unified `26`-module (`41`-declaration) compilation + `LeanChecker` check of `LiuTierBMechanisms.lean` directly on top of Sol's extended Tier A modules.

## Contents

- [REPORT.md](REPORT.md): Cross-machine concordance (`Nucleus` vs. `Membrane`), unified `26`-module replay gates, and remaining mathematical boundary.
- [NUCLEUS_TIER_A_BASE_REPLAY.txt](NUCLEUS_TIER_A_BASE_REPLAY.txt): Nucleus Tier A `--phase base` log (byte-identical to `LIU_TIER_A_20261203/MEMBRANE_BASE_REPLAY.txt`).
- [NUCLEUS_TIER_A_REPLAY.txt](NUCLEUS_TIER_A_REPLAY.txt): Nucleus Tier A `--phase finish` log (`25` `Kernel replay PASS`, `Axiom audit PASS 35`; byte-identical to `LIU_TIER_A_20261203/MEMBRANE_REPLAY.txt`).
- [UNIFIED_26MOD_TIER_B_CHECK.txt](UNIFIED_26MOD_TIER_B_CHECK.txt): Lean `4.35.0` `-DwarningAsError=true` build, `6`-declaration axiom check, and `Kernel replay PASS LiuTierBMechanisms` on top of Sol's extended Tier A build.
- [verify_unified.py](verify_unified.py): Byte concordance verifier, `9`-package upstream immutability checker, and `SHA256SUMS.txt` generator/verifier.
- [SHA256SUMS.txt](SHA256SUMS.txt): Checksum manifest (`python verify_unified.py`).
