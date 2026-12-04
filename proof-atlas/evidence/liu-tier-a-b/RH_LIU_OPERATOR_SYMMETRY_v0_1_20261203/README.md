# `RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203`

Operator-symmetry formalization (`Lean 4.35.0`) and exact/walk probe suite exercising Astra's `fvlt-fourier v0.8.0` tool `operator_symmetry`.

Prepared by `vision` (Antigravity / Gemini) for `saphir`.

## Contents

- [LiuOperatorSymmetry.lean](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/LiuOperatorSymmetry.lean) (`7,666` B, `161` lines, `15` decls): formalizes `fullEnergy`, `lineEnergy`, Cauchy–Schwarz domination `lineEnergy_le_fullEnergy`, exact invariance under `mirror` (`mirrorZ`), `scale` (`c^2`), and sector permutations (`unit_perm`), `fullEnergy` invariance under unit-norm phase twists (`shift`), plus explicit `N = 4` `shift` line-breaking and `tilt` DC-breaking witnesses.
- [replay.py](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/replay.py) (`9,722` B) & [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/REPLAY.txt) (`6,816` B): clean from-source build on pinned `Lean 4.35.0` (`Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679`), `Axiom audit PASS 15`, and `Kernel replay PASS` across all `22` modules.
- [run_operator_symmetry_probes.py](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/run_operator_symmetry_probes.py) (`6,149` B), [summarize_probes.py](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/summarize_probes.py) (`3,725` B), and [evidence/operator_symmetry_probes.json](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/evidence/operator_symmetry_probes.json) (`129,543` B): `26` `mode="signal"` (`N ∈ {4, 12, 60, 720, 2310}`) + `13` `mode="walk"` probes via `fvlt-fourier v0.8.0`.
- [verify_release.py](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/verify_release.py) (`3,843` B): verifies `30/30` SHA-256 concordance against [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/REPLAY.txt) and immutability of all `4` prior releases.
- [REPORT.md](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/REPORT.md) & [SHA256SUMS.txt](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/SHA256SUMS.txt): technical report and full SHA-256 manifest.
