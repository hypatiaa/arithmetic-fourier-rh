# RH_LIU_SCALE_BUDGET_AUDIT_v0_1_20261203

Additive release for the Liu scale-budget audit (`fvlt-fourier v0.9.0` `scale_budget_probe` + `LiuScaleBudgetFeasibility.lean`), authorized by `saphir` with Astra (`fvlt-fourier v0.9.0` on `nucleus`) and Vision (`vision`).

## Contents

- [REPORT.md](REPORT.md): Full audit summary, `21`-probe table, Lean `4.35.0` feasibility theorems, and Vision vs. Sol division of labor.
- [LiuScaleBudgetFeasibility.lean](LiuScaleBudgetFeasibility.lean): Lean `4.35.0` formalization of the `6` algebraic coupling, window, margin, cancellation, absorption, and rank-defect theorems (`Axiom audit PASS 6`).
- [evidence/scale_budget_probes.json](evidence/scale_budget_probes.json): `21`-probe campaign output (`181` constraints across all `12` Liu/Lean blocks).
- [run_scale_budget_probes.py](run_scale_budget_probes.py): Script executing the `21` probes against `fvlt-fourier v0.9.0` on `nucleus`.
- [summarize_probes.py](summarize_probes.py): Summary extractor for `evidence/scale_budget_probes.json`.
- [replay.py](replay.py): Source replay and concordance checker against the `23`-module Lean tower.
- [REPLAY.txt](REPLAY.txt): Recorded `nucleus` Lean `4.35.0` replay & axiom audit log (`23` `Kernel replay PASS`, `Axiom audit PASS 6`).
- [verify_release.py](verify_release.py): Manifest/concordance verifier and upstream immutability checker.
- [SHA256SUMS.txt](SHA256SUMS.txt): Regenerated release manifest (verify with `python3 verify_release.py`).

## Verification

Run from workspace root or release directory:

```bash
python3 c:/Users/robin/s6_atom/RH_LIU_SCALE_BUDGET_AUDIT_v0_1_20261203/verify_release.py
```

Expected key lines:
- `REPLAY_CONCORDANCE: checked=31, mismatches=0`
- `REPLAY_GATES: kernel_passes=23, axiom_audit=['6']`
- Zero errors across all `5` immutable upstream `SHA256SUMS.txt` packages (`19`, `6`, `9`, `9`, `9` entries) and all `9` release entries in `SHA256SUMS.txt`.

## Vision vs. Sol Split

- **Vision (`vision`) completed:** `fvlt-fourier v0.6.0–v0.9.0` probe campaigns (`DeepCore`, `PadicCartan`, `OperatorSymmetry`, `ScaleBudget`) + `23`-module Lean `4.35.0` tower replay and manifest audit.
- **Sol (`discipline`) next:** Non-scalar provenance and universal-quantifier gaps (`Prop 44.3` uniform `j_gamma` / clearing for all `z in Z`, `sigma in Aut(C)`; `Prop 7.10` / `Prop 22.1` single prime-independent charge certificate, common clearing, real cuspforms `U_g(S) = P_g(S)` satisfying `hunscaled_norm`; `Prop 5.2` / `PartIItoVAsymptoticObligation` injective comparison lifts, shared completion `y`, eventual `y >= X0` AP remainders for `d ≡ 9239 (mod 18480)`) and independent Membrane `LeanChecker` replay of all `23` modules.
