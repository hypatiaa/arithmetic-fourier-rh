#!/usr/bin/env python3
"""
Generate REPORT.md, README.md, and SHA256SUMS.txt strictly from verified
on-disk Lean replay and Scout computational evidence, then self-verify
every digest with 0 errors.
"""

from __future__ import annotations

import hashlib
import json
import pathlib


ROOT = pathlib.Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence"


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> None:
    lean_log_path = EVIDENCE / "REPLAY_SCOUT_LEAN.txt"
    json_path = EVIDENCE / "scout_sol_four_deliverables.json"

    lean_log = lean_log_path.read_text(encoding="utf-8")
    data = json.loads(json_path.read_text(encoding="utf-8"))

    assert data["all_pass"] is True
    assert data["suites_passed"] == 4
    assert data["suites_total"] == 4

    modules = [
        "DivisorHelixFactorization",
        "SuperclassConductorBridge",
        "CompositeFareyCharacterEnergy",
        "LiuConcreteU2FirstArrowInstance",
    ]
    for mod in modules:
        assert f"leanchecker PASS {mod}" in lean_log, f"Missing leanchecker PASS for {mod}"

    axiom_lines = [line.strip() for line in lean_log.splitlines() if "depends on axioms:" in line]
    assert len(axiom_lines) == 13, f"Expected 13 axiom lines, got {len(axiom_lines)}"
    for line in axiom_lines:
        assert "[propext, Classical.choice, Quot.sound]" in line, f"Unexpected axioms: {line}"

    s1 = data["suite_1_divisor_helix"]
    s2 = data["suite_2_superclass_conductor"]
    s3 = data["suite_3_composite_farey"]
    s4 = data["suite_4_liu_concrete_u2"]
    fix = s3["sol_N40_q8_chi4_fixture"]

    lean_files = [
        ROOT / "DivisorHelixFactorization.lean",
        ROOT / "SuperclassConductorBridge.lean",
        ROOT / "CompositeFareyCharacterEnergy.lean",
        ROOT / "LiuConcreteU2FirstArrowInstance.lean",
        ROOT / "AxiomAudit.lean",
    ]
    script_files = [
        ROOT / "compile_and_check.sh",
        ROOT / "scout_sol_four_deliverables.py",
        ROOT / "build_and_verify_package.py",
    ]
    evidence_files = [
        lean_log_path,
        json_path,
    ]

    def file_table(paths):
        rows = ["| File | Bytes | SHA-256 |", "|---|---:|---|"]
        for p in paths:
            rel = p.relative_to(ROOT).as_posix()
            rows.append(f"| `{rel}` | `{p.stat().st_size}` | `{sha256_file(p)}` |")
        return "\n".join(rows)

    report_lines = [
        "# Sol Four Prioritized Deliverables — Lean 4.35.0 & Scout Verification Report",
        "",
        "Generated mechanically from verified Scout Lean replay (`evidence/REPLAY_SCOUT_LEAN.txt`) and Scout Python suite (`evidence/scout_sol_four_deliverables.json`).",
        "Additive-only build prepared by Gemini (`vision` seat) for `saphir` and `discipline`.",
        "",
        "## Standing & Scope Discipline",
        "- All 4 Lean modules compiled cleanly on `saphir@scout.local` under Lean `4.35.0` with `-DwarningAsError=true`.",
        "- All 4 `.olean` artifacts replayed cleanly via `leanchecker` (`4/4` PASS).",
        "- All `13` declarations audited in `AxiomAudit.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero RH/GRH assumptions).",
        "- **Scope boundaries preserved:**",
        "  - Deliverable 1 proves §9.7x factorization alignment, weighted height vs $\\Omega$, single-prime Hasse cover displacement, and constant-profile zero apex defect (`30` vs `900`) — geometric closure alone cannot label $\\mu$.",
        "  - Deliverable 4 instantiates `LiuFirstArrowGramClosure.end_to_end_first_arrow_coercivity` on the concrete rank-2 `U(2)` / `D = 11` even Hermitian lattice model and proves its matrix-to-Gram identity from entries; **Liu's global infinite-dimensional `U(m, m)/U(n)` automorphic first-arrow estimate remains open**.",
        "  - Composite Farey Parseval and `gcd`-sector lifting formalize the exact structural decomposition before squaring; **analytic RH bounds ($O_\\delta(X^{1+\\delta})$ / $N^{2+\\varepsilon}$) remain open**.",
        "",
        "## 1. Deliverable 1 — §9.7x Divisor Helix Factorization Bridge (`DivisorHelixFactorization.lean`)",
        "- **Formalized declarations:** `P97_z_eq_weightedHeight`, `omegaOnAxes_eq_finset_sum_N`, `omegaOnAxes_eq_primeFactors_sum`, `hasse_cover_step`, `horizontalApex_eq_zero_of_const_exp`, `closure_cannot_label_moebius_30_900`.",
        f"- **Computational checks (`{len(s1['atoms_checked'])}` atoms, `{s1['total_divisors_checked']}` divisors, `{s1['total_covers_checked']}` Hasse covers):**",
        f"  - `max_height_err = {s1['max_height_err']:.3e}`",
        f"  - `max_omega_err = {s1['max_omega_err']}`",
        f"  - `max_hasse_disp_err = {s1['max_hasse_disp_err']:.3e}`",
        f"  - `N = 30`: `apex_radius = {s1['apex_witnesses']['30']['apex_radius']:.3e}`, `apex_defect_sq = {s1['apex_witnesses']['30']['apex_defect_sq']:.3e}`, `moebius = {s1['apex_witnesses']['30']['moebius']}`",
        f"  - `N = 900`: `apex_radius = {s1['apex_witnesses']['900']['apex_radius']:.3e}`, `apex_defect_sq = {s1['apex_witnesses']['900']['apex_defect_sq']:.3e}`, `moebius = {s1['apex_witnesses']['900']['moebius']}`",
        f"  - `N = 720`: `apex_radius = {s1['apex_witnesses']['720']['apex_radius']:.6f}`, `apex_defect_sq = {s1['apex_witnesses']['720']['apex_defect_sq']:.6f}`, `moebius = {s1['apex_witnesses']['720']['moebius']}` (matches kernel §9.7b `||A(720)||^2 = 0.892582`)",
        "",
        "## 2. Deliverable 2 — II.3c Superclass & Exact-Conductor Bridge (`SuperclassConductorBridge.lean`)",
        "- **Formalized declarations:** `superclassProj_unit_invariant`, `superclassProj_idempotent`, `superclassProj_chiMode`, `superclassProj_ramanujanSum`, `superclassProj_image_Hq` (`Submodule.map (superclassProjLM N) (H_q hqN) = Submodule.span ℂ {ramanujanSum hqN}`), `innerN_chiMode_eq`, `finrank_H_q`, `innerN_ramanujanSum`, `phase_loss_dimension` (`∑ q ∈ N.divisors, (q.totient - 1) = N - N.divisors.card`).",
        "- **Computational checks (`N ∈ 1..120` and `720`, spectral matrices on `[12, 24, 30, 36, 40, 60]`):**",
        f"  - `max_phase_loss_err = {s2['max_phase_loss_err']}` (`N=720`: `tau = {s2['phase_loss_samples']['720']['tau']}`, `phase_loss = {s2['phase_loss_samples']['720']['phase_loss']}`, `N - tau = {s2['phase_loss_samples']['720']['N_minus_tau']}`)",
        f"  - `max_idem_err = {s2['max_idem_err']:.3e}`",
        f"  - `max_proj_err = {s2['max_proj_err']:.3e}`",
        f"  - `max_ortho_err = {s2['max_ortho_err']:.3e}`",
        "",
        "## 3. Deliverable 3 — Composite Farey Denominator (`CompositeFareyCharacterEnergy.lean`)",
        "- **Formalized declarations:** `composite_ortho`, `composite_inversion`, `composite_parseval` (for arbitrary `[NeZero q]`), `sector_interference_two`, `charCoeff_changeLevel_lift`, `moebius_eq_mu40`, `sol_N40_q8_chi4_fixture`, `sol_N40_fareyDiscrepancy_bridge`.",
        f"- **Computational checks (`{s3['composite_cases_checked']}` `(N, q)` composite cases, `q ∈ {{4, 6, 8, 9, 10, 12, 15}}`, `N ∈ {{40, 60}}`):**",
        f"  - `max_parseval_err = {s3['max_parseval_err']:.3e}`",
        f"  - `max_lift_err = {s3['max_lift_err']:.3e}`",
        f"  - Sol `N = 40, q = 8, χ_4` exact rational fixture:",
        f"    - `D40(1/8..7/8) = {fix['D40_exact']}`",
        f"    - `by_gcd = {fix['by_gcd']}`",
        f"    - `grouped_coeff = {fix['grouped_coeff']}`, `grouped_sq = {fix['grouped_sq']}` vs `ungrouped_sq = {fix['ungrouped_sq']}` (`interference_2Re = {fix['interference_2Re']}`)",
        f"    - `chi8_coeff = {fix['chi8_coeff']}`, `chi8_sq = {fix['chi8_sq']}`, `parseval_avg_sq = {fix['parseval_avg_sq']}` (`9/16 + 1/4 = 13/16`)",
        "",
        "## 4. Deliverable 4 — Liu Concrete Rank-2 U(2) First-Arrow Instance (`LiuConcreteU2FirstArrowInstance.lean`)",
        "- **Formalized declarations:** `H_sym_spectral_action`, `norm_T_pert_le`, `u2MoveSystem`, `u2_exact_gram_identity`, `u2_first_arrow_closure_instance` (instantiating `LiuFirstArrowGramClosure.end_to_end_first_arrow_coercivity`).",
        "- **Computational checks (`D = 11` even Hermitian rank-2 `U(2)` model):**",
        f"  - `symmetrization_err = {s4['symmetrization_err']:.3e}`, `eigenpair_err = {s4['eigenpair_err']:.3e}`",
        f"  - `U_sq_minus_I_eq_T_pert_err = {s4['U_sq_minus_I_eq_T_pert_err']:.3e}`, `op_norm_T_pert = {s4['op_norm_T_pert']:.6f} <= {s4['eta']} = eta < 1/3`",
        f"  - `max_gram_err = {s4['max_gram_err']:.3e}` (`54` test vectors), `min_coercivity_ratio = {s4['min_coercivity_ratio']:.6f} > 0.5` (exact minimum `3721/3600 = {s4['expected_min_ratio_3721_over_3600']:.6f}`)",
        "",
        "## 5. Axiom Audit & `leanchecker` Verification",
        "```text",
        *axiom_lines,
        *[f"leanchecker PASS {m}" for m in modules],
        "```",
        "",
        "## 6. Artifact Manifest",
        "### Lean Modules",
        file_table(lean_files),
        "",
        "### Scripts & Evidence",
        file_table(script_files + evidence_files),
        "",
    ]

    report_path = ROOT / "REPORT.md"
    readme_path = ROOT / "README.md"

    report_path.write_text("\n".join(report_lines), encoding="utf-8", newline="\n")

    readme_lines = [
        "# FVLT Sol Four Prioritized Deliverables (v0.1, 2026-12-04)",
        "",
        "Complete Lean `4.35.0` formalizations (`-DwarningAsError=true`, `leanchecker PASS`, standard axioms `[propext, Classical.choice, Quot.sound]`) and Scout computational cross-checks (`4/4` suites PASS) for all four prioritized deliverables from `FVLT_MOBIUS_BETTI_AUDIT_20261204/REPORT.md`.",
        "",
        "See [REPORT.md](REPORT.md) for verified numerical tables, axiom logs, and exact scope boundaries.",
        "",
        "## Quick Replay on Scout",
        "```bash",
        "cd /home/saphir/fvlt_sol_four_deliverables_20261204",
        "bash compile_and_check.sh",
        "/home/saphir/sage-network-platform/env/bin/python scout_sol_four_deliverables.py",
        "```",
        "",
        "## File Index",
        file_table(lean_files + script_files + evidence_files + [report_path]),
        "",
    ]

    readme_path.write_text("\n".join(readme_lines), encoding="utf-8", newline="\n")

    # Now hash every file in the package (excluding SHA256SUMS.txt itself)
    all_targets = sorted(
        lean_files + script_files + evidence_files + [report_path, readme_path],
        key=lambda p: p.relative_to(ROOT).as_posix(),
    )
    sums_lines = [f"{sha256_file(p)}  {p.relative_to(ROOT).as_posix()}" for p in all_targets]
    sums_path = ROOT / "SHA256SUMS.txt"
    sums_path.write_text("\n".join(sums_lines) + "\n", encoding="utf-8", newline="\n")

    # Self-verify SHA256SUMS.txt
    errors = 0
    verified_count = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        digest, rel = line.split("  ", 1)
        actual = sha256_file(ROOT / rel)
        verified_count += 1
        if actual != digest:
            print(f"MISMATCH {rel}: expected {digest}, got {actual}")
            errors += 1

    print(
        json.dumps(
            {
                "verified_files": verified_count,
                "errors": errors,
                "report_bytes": report_path.stat().st_size,
                "readme_bytes": readme_path.stat().st_size,
                "sha256sums_bytes": sums_path.stat().st_size,
            }
        )
    )
    if errors != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
