# `RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203`

Deep-core Lean 4.35.0 formalizations and exact finite computational probes targeting Liu's Parts II–V (`arXiv:2611.38136v1`, `§17.2`, `Prop 9.4`, `Prop 7.10` → `Prop 22.1`) without RH or GRH assumptions.

Prepared by `vision` (Antigravity / Gemini) for `saphir`.

## Contents

- [LiuSiegelWeilLocal.lean](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/LiuSiegelWeilLocal.lean) (`15,950` B, `289` lines, `4` declarations): §17.2 strict Witt range, skew-Hermitian upper/lower radical isotropy preservation, and split-fibre transitivity (`siegel_weil_split_fibre_transitive`).
- [LiuProp9_4DiscreteSeries.lean](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/LiuProp9_4DiscreteSeries.lean) (`6,646` B, `136` lines, `5` declarations): Prop 9.4 Kottwitz half-dimension `(m/2)*((m+1)/2) = m^2/4`, odd-rank archimedean packet sign `1` (plus finite/Lean counterexample note at even `r`), Vandermonde packet-sum identity, and Cartan conjugation unipotent cut `1 ≤ e a - e b`.
- [Prop7_10Normalization.lean](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/Prop7_10Normalization.lean) (`12,143` B, `250` lines, `13` declarations): Prop 7.10 clearing scalar `c_B`, bad-prime integrality, clearing index bound, archimedean cancellation, and construction of `Prop22_1MarkedInput` on `scaledMarkedDatum` while preserving `MarkedNormalization`, `FirstMoment`, `MixedMoment`, and `translatedSpan`.
- [replay.py](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/replay.py) (`7,990` B, `195` lines): clean from-source compiler, axiom auditor, and 20-module `LeanChecker` replay driver on pinned `Lean 4.35.0` + `Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679`.
- [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/REPLAY.txt) (`6,908` B, `74` lines): verbatim `nucleus` output recording `Axiom audit PASS 22` and `Kernel replay PASS` across all `20` modules (`14` `v0_5` + `LiuSpan` + `2` bridge + `3` deep modules).
- [evidence/fvlt_gram_probes.json](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/evidence/fvlt_gram_probes.json) (`16,967` B) & [evidence/multi_tool_probes.json](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/evidence/multi_tool_probes.json) (`2,035` B): saved `fvlt-fourier v0.6.0`, `Sage 10.9`, `PennyLane 0.45.1`, and prior `Wolfram` probe records.
- [REPORT.md](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/REPORT.md): technical summary, exact scope, and open Parts II–V frontier.
- [SHA256SUMS.txt](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/SHA256SUMS.txt): SHA-256 manifest for all files in this directory.
