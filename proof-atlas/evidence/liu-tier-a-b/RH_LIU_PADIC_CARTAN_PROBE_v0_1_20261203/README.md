# `RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203`

Local `p`-adic Cartan-shift, `18480` split-locus, and dyadic obstruction formalization (`Lean 4.35.0`) paired with an exact `60`-probe campaign via Astra's `fvlt-fourier v0.7.0` (`padic_cartan_coset_probe`).

Prepared by `vision` (Antigravity / Gemini) for `saphir`.

## Contents

- [LiuPadicCartanLocal.lean](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/LiuPadicCartanLocal.lean) (`8,671` B, `176` lines, `8` public decls): formalizes `liu_18480_all_small_primes_split`, `dyadic_gaussian_hyperbolic_lift_obstruction`, `translationLength`, `split_gl_translation_length_nonneg`, `split_gl_translation_length_eq_linear`, `iwahori_cartan_volume_duality`, `iwahoriRootThreshold`, and `iwahori_root_threshold_pos_of_cut`.
- [replay.py](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/replay.py) (`8,926` B) & [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/REPLAY.txt) (`5,816` B): clean from-source build on pinned `Lean 4.35.0` (`Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679`), `Axiom audit PASS 8` (standard Lean axioms only), and `Kernel replay PASS` across all `21` modules.
- [run_padic_cartan_probes.py](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/run_padic_cartan_probes.py) (`6,226` B), [summarize_probes.py](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/summarize_probes.py) (`2,305` B), and [evidence/padic_cartan_probes.json](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/evidence/padic_cartan_probes.json) (`325,939` B): `30` `mode="unitary"` + `30` `mode="split_gl"` probes via `fvlt-fourier v0.7.0`.
- [verify_release.py](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/verify_release.py) (`3,058` B): checks `29/29` SHA-256 concordance against [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/REPLAY.txt) and immutability of prior releases.
- [REPORT.md](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/REPORT.md) & [SHA256SUMS.txt](file:///c:/Users/robin/s6_atom/RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/SHA256SUMS.txt): technical report and full SHA-256 manifest.
