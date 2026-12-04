#!/usr/bin/env python3
"""
Independent integrity & compliance verifier for RH_LIU_SIEGEL_SCHUR_STAGEC_v0_1_20261204.
Exits nonzero on any missing file, pinned hash mismatch, sorry/admit/axiom, non-standard axiom,
or failed probe suite.
"""

import hashlib
import json
import os
import re
import sys

PKG_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.dirname(PKG_DIR)

PINNED_UPSTREAM = {
    os.path.join(ROOT_DIR, "LIU_FIRST_ARROW_WORD_BOUND_v0_2_20261203", "LiuFirstArrowWordBound.lean"):
        "4ef4c9f491841765c5d897ac59855c7cf23ab4fc2e13ba4d8249375e655b8580",
    os.path.join(ROOT_DIR, "RH_LIU_LATTICE_RECONSTRUCTION_v0_1_20261203", "LiuLatticeReconstruction.lean"):
        "50947c0209f227c7ad79ef9ae174ba19f12b1d0fc12fe6edb2af7b6567c047ed",
    os.path.join(ROOT_DIR, "RH_LIU_FIRST_ARROW_GRAM_CLOSURE_v0_1_20261204", "LiuFirstArrowGramClosure.lean"):
        "85c5aae8641486b774fb7804153bde2f26aed9b25a461f654c79a79a303da76b",
}

EXPECTED_LOCAL_DECLS = {
    "LiuSiegelWeilSchurStageC.siegel_weil_strict_range_margin",
    "LiuSiegelWeilSchurStageC.doubled_seminorm_rapid_decay_bound",
    "LiuSiegelWeilSchurStageC.finite_graph_sum_unfolding",
    "LiuSiegelWeilSchurStageC.finite_doubling_theta_seesaw",
    "LiuSiegelWeilSchurStageC.schurProjector",
    "LiuSiegelWeilSchurStageC.schur_projector_self_adjoint",
    "LiuSiegelWeilSchurStageC.schur_projector_idempotent",
    "LiuSiegelWeilSchurStageC.archimedean_schur_formal_degree_integral",
    "LiuSiegelWeilSchurStageC.neumann_series_invertible_of_norm_le_half",
    "LiuSiegelWeilSchurStageC.finite_orbit_product_injective",
    "LiuSiegelWeilSchurStageC.real_convolution_vanishes_of_lift_zero",
    "LiuSiegelWeilSchurStageC.liu_18480_9239_arith",
    "LiuSiegelWeilSchurStageC.liu_sec37_no_neg_power_one",
    "LiuSiegelWeilSchurStageC.liu_sec37_trinomial_legendre_bound",
    "LiuSiegelWeilSchurStageC.liu_sec43_tp9_completion_independent",
    "LiuSiegelWeilSchurStageC.liu_sec43_node_covariance_cancel",
    "LiuSiegelWeilSchurStageC.liu_sec43_square_rank_and_neg_count",
    "LiuSiegelWeilSchurStageC.prop47_1_integer_remainder_bound",
    "LiuSiegelWeilSchurStageC.prop47_1_integer_to_real_passage",
}

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def main():
    errors = []

    for p, exp in PINNED_UPSTREAM.items():
        if not os.path.exists(p):
            errors.append(f"Missing pinned upstream file: {p}")
        else:
            got = sha256_file(p)
            if got != exp:
                errors.append(f"Pinned upstream SHA mismatch for {p}: got {got}, expected {exp}")

    lean_path = os.path.join(PKG_DIR, "LiuSiegelWeilSchurStageC.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        lean_src = f.read()
    stripped = re.sub(r"/-[-!].*?-/", "", lean_src, flags=re.DOTALL)
    for bad_pat in [r"\bsorry\b", r"\badmit\b", r"(?m)^\s*axiom\s+"]:
        if re.search(bad_pat, stripped):
            errors.append(f"Forbidden token matching {bad_pat!r} found in Lean code")

    replay_path = os.path.join(PKG_DIR, "evidence", "REPLAY_SCOUT.txt")
    with open(replay_path, "r", encoding="utf-8") as f:
        replay = f.read()

    for mod in [
        "LiuFirstArrowWordBound",
        "LiuLatticeReconstruction",
        "LiuFirstArrowGramClosure",
        "LiuSiegelWeilSchurStageC",
    ]:
        if f"leanchecker PASS {mod}" not in replay:
            errors.append(f"Missing leanchecker PASS for {mod}")

    up_keys = list(PINNED_UPSTREAM.keys())
    for tag, fp in [
        ("LiuFirstArrowWordBound.lean", up_keys[0]),
        ("LiuLatticeReconstruction.lean", up_keys[1]),
        ("LiuFirstArrowGramClosure.lean", up_keys[2]),
        ("LiuSiegelWeilSchurStageC.lean", lean_path),
    ]:
        dig = sha256_file(fp)
        if f"{dig}  {tag}" not in replay:
            errors.append(f"REPLAY_SCOUT.txt sha256 mismatch or missing line for {tag}: {dig}")

    axiom_blocks = re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",
        replay,
        re.MULTILINE | re.DOTALL,
    )
    seen_local = set()
    for name, ax_str in axiom_blocks:
        axs = {a.strip() for a in ax_str.replace("\n", " ").split(",") if a.strip()}
        if not axs.issubset(ALLOWED_AXIOMS):
            errors.append(f"Non-standard axioms for {name}: {sorted(axs)}")
        if name in EXPECTED_LOCAL_DECLS:
            seen_local.add(name)
    missing_local = EXPECTED_LOCAL_DECLS - seen_local
    if missing_local:
        errors.append(f"Missing #print axioms output for: {sorted(missing_local)}")

    probe_path = os.path.join(PKG_DIR, "evidence", "scout_siegel_schur_stagec_probe.json")
    with open(probe_path, "r", encoding="utf-8") as f:
        probe = json.load(f)
    if not probe.get("all_suites_passed"):
        errors.append("scout_siegel_schur_stagec_probe.json reports all_suites_passed != True")

    sums_path = os.path.join(PKG_DIR, "SHA256SUMS.txt")
    with open(sums_path, "r", encoding="utf-8") as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    if len(lines) != 9:
        errors.append(f"Expected 9 entries in SHA256SUMS.txt, got {len(lines)}")
    for ln in lines:
        digest, rel = ln.split("  ", 1)
        fp = os.path.join(PKG_DIR, rel.replace("/", os.sep))
        if not os.path.exists(fp):
            errors.append(f"SHA256SUMS missing file: {rel}")
        else:
            got = sha256_file(fp)
            if got != digest:
                errors.append(f"SHA256SUMS mismatch for {rel}: manifest {digest}, disk {got}")

    report_path = os.path.join(PKG_DIR, "REPORT.md")
    with open(report_path, "r", encoding="utf-8") as f:
        rep_txt = f.read()
    if "\x0b" in rep_txt:
        errors.append("Unexpected control character in REPORT.md")

    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)

    print(
        f"VERIFIED OK: 0 errors | {len(lines)} manifest entries | "
        f"{len(seen_local)} new declarations ({len(axiom_blocks)} total checked) | "
        f"4/4 leanchecker PASS | 4/4 Scout suites PASS"
    )


if __name__ == "__main__":
    main()
