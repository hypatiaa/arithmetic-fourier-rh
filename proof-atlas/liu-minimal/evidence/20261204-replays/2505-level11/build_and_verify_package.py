"""Build REPORT.md, README.md, and SHA256SUMS.txt from verified Scout evidence
and verify byte-level hashes, leanchecker results, standard axioms, and all suites.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_lean_replay(text: str) -> dict:
    # Handle UTF-8 BOM if Out-File on Windows wrote one.
    clean = text.lstrip("\ufeff")
    lines = [line.strip() for line in clean.splitlines()]
    lean_version = next((l for l in lines if l.startswith("Lean (version ")), "")
    sha_rows = []
    for l in lines:
        m = re.match(r"^([0-9a-f]{64})\s+(\S+\.lean)$", l)
        if m:
            sha_rows.append({"file": m.group(2), "sha256": m.group(1)})
    leanchecker_passes = [
        l.split()[-1] for l in lines if l.startswith("leanchecker PASS ")
    ]
    axiom_lines = []
    for l in lines:
        m = re.match(r"^'([^']+)'\s+depends on axioms:\s+\[([^\]]+)\]$", l)
        if m:
            axs = [a.strip() for a in m.group(2).split(",")]
            axiom_lines.append({"decl": m.group(1), "axioms": axs})
    # Collect unique AxiomAudit lines separately from compile-time #print axioms.
    in_audit = False
    audit_decls = []
    for l in lines:
        if l.startswith("=== AxiomAudit.lean ==="):
            in_audit = True
            continue
        if l.startswith("=== "):
            in_audit = False
        if in_audit:
            m = re.match(r"^'([^']+)'\s+depends on axioms:\s+\[([^\]]+)\]$", l)
            if m:
                axs = [a.strip() for a in m.group(2).split(",")]
                audit_decls.append({"decl": m.group(1), "axioms": axs})

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    bad_axioms = [a for a in axiom_lines if not set(a["axioms"]).issubset(allowed)]
    has_sorry = any("sorry" in l.lower() for l in lines if not l.startswith("==="))
    has_error = any(": error" in l for l in lines)
    return {
        "lean_version": lean_version,
        "sha_rows": sha_rows,
        "leanchecker_passes": leanchecker_passes,
        "audit_decls": audit_decls,
        "bad_axioms": bad_axioms,
        "has_sorry": has_sorry,
        "has_error": has_error,
    }


def build_and_verify() -> int:
    tool_path = EVIDENCE / "scout_tool_check.json"
    lean_log_path = EVIDENCE / "REPLAY_SCOUT_LEAN.txt"
    comp_path = EVIDENCE / "scout_level11_petersson_virasoro.json"

    for req in (tool_path, lean_log_path, comp_path):
        if not req.exists():
            raise FileNotFoundError(f"Missing required evidence file: {req}")

    tool_data = json.loads(tool_path.read_text(encoding="utf-8-sig"))
    comp_data = json.loads(comp_path.read_text(encoding="utf-8-sig"))
    lean_data = parse_lean_replay(lean_log_path.read_text(encoding="utf-8-sig"))

    # Strict verification assertions
    errors = []
    if tool_data["neo"]["server_info"]["version"] != "0.15.0" or tool_data["neo"]["tool_count"] != 26:
        errors.append("Neo fvlt-fourier version/tool_count mismatch")
    if tool_data["scout"]["direct_info"]["version"] != "0.15.0" or len(tool_data["scout"]["direct_tools"]) != 26:
        errors.append("Scout fvlt-fourier version/tool_count mismatch")
    expected_mods = [
        "VirasoroOccupation",
        "VirasoroEnergyRecurrence",
        "VirasoroHilbertDomain",
        "DirectedLadder",
        "LiuFirstArrowPairing",
    ]
    if lean_data["leanchecker_passes"] != expected_mods:
        errors.append(f"leanchecker mismatch: {lean_data['leanchecker_passes']}")
    if lean_data["bad_axioms"] or lean_data["has_sorry"] or lean_data["has_error"]:
        errors.append("Lean replay axiom/sorry/error failure")
    if len(lean_data["audit_decls"]) < 30:
        errors.append(f"Expected >= 30 audited declarations, got {len(lean_data['audit_decls'])}")
    if not comp_data.get("all_passed"):
        errors.append("Scout computation suites failed")
    if errors:
        print("VERIFICATION FAILED:", errors)
        return 1

    s1 = comp_data["suite1_level11_f11"]
    s2 = comp_data["suite2_brandt_B11_petersson"]
    s3 = comp_data["suite3_prop5_2_tuple_inspector"]
    s4 = comp_data["suite4_virasoro_directed_ladder"]

    artifact_list = [
        "check_tools.py",
        "compile_and_check_lean.sh",
        "AxiomAudit.lean",
        "scout_level11_petersson_virasoro.py",
        "build_and_verify_package.py",
        "evidence/scout_tool_check.json",
        "evidence/REPLAY_SCOUT_LEAN.txt",
        "evidence/scout_level11_petersson_virasoro.json",
    ]

    lines = [
        "# Independent Scout Verification: Tooling `v0.15.0`, Virasoro/Directed-Ladder Lean Replay, Level-11 $B_{11,\\infty}$ Brandt Petersson Model, & Split Verification",
        "",
        "Prepared for `saphir` (Vision seat). All hashes, byte counts, Lean outputs, and computational tables below are script-generated directly from verified files on disk.",
        "",
        "## 1. Tooling Status (`fvlt-fourier v0.15.0` on Neo & Scout)",
        "",
        f"- **Neo MCP Server:** `{tool_data['neo']['local_mcp_server_path']}` (LF SHA-256 `{tool_data['neo']['local_mcp_server_sha256']}`), version `{tool_data['neo']['server_info']['version']}`, **{tool_data['neo']['tool_count']} tools**, `probe.py` result `{json.dumps(tool_data['neo']['probe_result'])}`.",
        f"- **Scout MCP Server:** `{tool_data['scout']['target']}` (`mcp_server.py` CRLF-zip SHA-256 `{tool_data['scout']['mcp_server_sha256']}`), version `{tool_data['scout']['direct_info']['version']}`, **{len(tool_data['scout']['direct_tools'])} tools**, launcher `~/.local/bin/fvlt-fourier-mcp` `bin_7={tool_data['scout']['launcher_bin7']}`.",
        f"- **Antigravity Session Cache Note:** Current active conversation schema cache holds `{tool_data['neo']['antigravity_cached_schema_count']}` schemas; the `{len(tool_data['neo']['tools_missing_from_session_cache'])}` newly added tools not yet in the pre-loaded schema cache are `{', '.join(tool_data['neo']['tools_missing_from_session_cache'])}`. Note `mcp_config.json` `cwd` still points to `fvlt_fourier_mcp_v0_11_0_20261203` while `args[1]` already runs the `0.15.0` server script (`{tool_data['neo']['local_mcp_server_path']}`).",
        "",
        "## 2. Independent Scout Lean 4.35.0 & `leanchecker` Replay (Item 2)",
        "",
        f"- **Compiler:** `{lean_data['lean_version']}` (`-DwarningAsError=true` on Scout, zero warnings, zero `sorry`, zero errors).",
        f"- **Independent Kernel Replay (`leanchecker`):** `{len(lean_data['leanchecker_passes'])}/5` modules PASS (`{', '.join(lean_data['leanchecker_passes'])}`).",
        f"- **Audited Declarations (`AxiomAudit.lean`):** `{len(lean_data['audit_decls'])}` declarations across all 5 modules checked; all depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.",
        "",
        "| File (on Scout LF) | SHA-256 on Scout |",
        "|---|---|",
    ]
    for row in lean_data["sha_rows"]:
        lines.append(f"| `{row['file']}` | `{row['sha256']}` |")

    lines.extend([
        "",
        "## 3. Exact Level-11 Cusp Form $f_{11}$ & $B_{11,\\infty}$ Brandt Petersson Model (Item 3)",
        "",
        f"- **Suite 1 ($f_{{11}} = \\eta(z)^2\\eta(11z)^2$, $n \\le {s1['n_max']}$):** `{s1['multiplicativity_pairs_checked']}` coprime pairs checked (`{len(s1['multiplicativity_failures'])}` failures), `{s1['prime_square_checks_count']}` prime-square checks (`{len(s1['prime_square_failures'])}` failures), `{s1['ramanujan_primes_checked']}` primes satisfy $|a_p| \\le 2\\sqrt{{p}}$ (`all_ok={s1['ramanujan_all_ok']}`). First eigenvalues $a_p$: `p=2:{s1['prime_coeffs_up_to_53']['2']}, 3:{s1['prime_coeffs_up_to_53']['3']}, 5:{s1['prime_coeffs_up_to_53']['5']}, 7:{s1['prime_coeffs_up_to_53']['7']}, 11:{s1['prime_coeffs_up_to_53']['11']}, 13:{s1['prime_coeffs_up_to_53']['13']}`.",
        f"- **Suite 2 ($B_{{11,\\infty}} = (-1,-11/\\mathbb{{Q}})$ Exact Brandt Lattice Enumeration):**",
        f"  - Maximal orders $\\mathcal{{O}}_1, \\mathcal{{O}}_2$ (`disc_O1={s2['disc_O1']}`), stabilizer half-unit orders `w1={s2['w1']}, w2={s2['w2']}`, Eichler mass `1/w1 + 1/w2 = {s2['eichler_mass_1_over_w1_plus_1_over_w2']}` (matches `(11-1)/12 = {s2['expected_eichler_mass_p_minus_1_over_12']}`).",
        f"  - Exact rational Petersson metric: `W_pet = diag({s2['petersson_metric_diag'][0]}, {s2['petersson_metric_diag'][1]})` (`petersson_sym_all_1_to_30={s2['petersson_sym_all_1_to_30']}`).",
        f"  - Eisenstein eigenvector `{s2['eisenstein_vec']}` (`norm_sq={s2['eisenstein_petersson_norm_sq']}`, `ok={s2['eisenstein_all_1_to_30_ok']}`); orthogonal cuspidal eigenvector `{s2['cuspidal_vec']}` (`norm_sq={s2['cuspidal_petersson_norm_sq']}`) matches **$a_n(f_{{11}})$ for every $1 \\le n \\le 30$** (`ok={s2['cuspidal_matches_f11_all_1_to_30']}`).",
        f"  - Sample Brandt matrices: `B(2)={s2['brandt_sample']['2']}`, `B(3)={s2['brandt_sample']['3']}`, `B(11)={s2['brandt_sample']['11']}`.",
        "",
        "### Non-Circular Feed into `fvlt-fourier v0.15.0` `Prop5_2TupleInspector` (`liu_first_arrow`)",
        "",
        "- **Scope & Standing:** Concrete **finite-dimensional level-11 Jacquet–Langlands Brandt-module Petersson toy realization**. Does **not** evaluate Liu's global infinite-dimensional $U(m,m)$ / $U(n)$ first-arrow Petersson inner products (`actual_first_arrow: \"open\"`). No matrix was ever defined by inverting the Gram identity: $A$, $B = A^* A$, and $V$ were constructed independently in $W_{\\text{pet}}$-coordinates from $B(2)$.",
        f"- **2D Brandt Perturbation Test (`A = I + (1/20) B(2)`, `||V - I||_Pet = {s3['brand_2d_v_minus_i_petersson_norm']}` <= 1/2, `16` ordered basis/eigen pairs):** `weighted_gram={s3['res_2d']['weighted_gram']['status']}`, `adjoint_return={s3['res_2d']['adjoint_return']['status']}`, `scaled_return={s3['res_2d']['scaled_return']['status']}`.",
        f"- **1D $f_{{11}}$ Cuspidal Subspace Test (`A = B(2) + 5I`, `<v_cusp, v_cusp>_Pet = 5`, `w0=2, B_xi=3, C=54`):** `weighted_gram={s3['res_cusp']['weighted_gram']['status']}`, `adjoint_return={s3['res_cusp']['adjoint_return']['status']}`, `scaled_return={s3['res_cusp']['scaled_return']['status']}`.",
        f"- **Negative Control (unweighted metric $I_2$ omitting $w_1=2, w_2=3$):** `weighted_gram={s3['res_neg_unweighted_metric']['weighted_gram']['status']}` (`first_difference: {s3['res_neg_unweighted_metric']['weighted_gram']['first_difference']}`).",
        "",
        "## 4. Independent Directed-Ladder Split & `VirasoroReadout` Verification (Suite 4)",
        "",
        f"- **`fvlt-fourier v0.15.0` `VirasoroReadout` on Scout:** `first_modes` `bin_7={s4['mcp_virasoro_first_modes_bin7']}`, `hilbert_example` `input_tail_norm_squared={s4['mcp_virasoro_hilbert_tail']}`, `directed_ladder(cutoff=21, shortcut=1)` `old_q_T_squared_X2={s4['mcp_virasoro_directed_k21']['bulk_old_q_T_squared_X2']}`.",
        "- **Independent Matrix Verification across $K \\in \\{9, 21, 45, 99, 123, 128\\}$:**",
        "",
        "| Cutoff $K$ | Localized `||G||_2` | Localized `||G-C||_2` (`< 8/19`) | Far-end `|T^2_{K-2,K} - T^2_{K,K-2}|` | Repeated-ladder Commutator Lower Bound (`> 3/32 = 0.09375`) |",
        "|---:|---:|---:|---:|---:|",
    ])
    for r1, r2 in zip(s4["first_only_rows"], s4["bulk_rows"]):
        lines.append(
            f"| {r1['K']} | {r1['norm_G']:.8f} | {r1['err_G_minus_C']:.8f} | {r1['far_endpoint_T2_reciprocity_diff']:.2e} | {r2['comm_lower_bound']:.8f} |"
        )

    lines.extend([
        "",
        "## 5. Package Artifact Checksums",
        "",
        "| File | Bytes | SHA-256 |",
        "|---|---:|---|",
    ])
    report_path = ROOT / "REPORT.md"
    readme_path = ROOT / "README.md"
    manifest_path = ROOT / "SHA256SUMS.txt"

    # First pass for artifact list hashes.
    rows_for_manifest = []
    for rel in artifact_list:
        p = ROOT / rel
        lines.append(f"| `{rel}` | {p.stat().st_size} | `{sha256_file(p)}` |")
        rows_for_manifest.append((rel, p.stat().st_size, sha256_file(p)))

    report_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    readme_lines = [
        "# RH Liu Level-11 Brandt Petersson, Virasoro/Directed-Ladder Lean Replay & Tooling Check (Scout v0.1)",
        "",
        "Prepared for `saphir` (Vision seat).",
        "",
        "- See `REPORT.md` for full script-generated results and caveats.",
        "- Run `python build_and_verify_package.py` to regenerate and verify all reports and `SHA256SUMS.txt` (`0` errors).",
    ]
    readme_path.write_text("\n".join(readme_lines) + "\n", encoding="utf-8")

    # Include REPORT.md and README.md in SHA256SUMS.txt; append REPORT/README rows cleanly?
    # Note REPORT.md tables lists inputs + evidence + scripts, and SHA256SUMS covers all files including REPORT.md and README.md.
    manifest_entries = rows_for_manifest + [
        ("REPORT.md", report_path.stat().st_size, sha256_file(report_path)),
        ("README.md", readme_path.stat().st_size, sha256_file(readme_path)),
    ]
    manifest_path.write_text(
        "\n".join(f"{digest}  {rel}" for rel, _, digest in manifest_entries) + "\n",
        encoding="utf-8",
    )

    # Verify manifest on disk
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        digest, rel = line.split(None, 1)
        actual = sha256_file(ROOT / rel)
        if actual != digest:
            print(f"HASH MISMATCH for {rel}: {actual} != {digest}")
            return 1

    print(
        json.dumps(
            {
                "verified_ok": True,
                "errors": 0,
                "leanchecker_passes": len(lean_data["leanchecker_passes"]),
                "audited_decls": len(lean_data["audit_decls"]),
                "manifest_entries": len(manifest_entries),
                "SHA256SUMS_sha256": sha256_file(manifest_path),
                "REPORT_sha256": sha256_file(report_path),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(build_and_verify())
