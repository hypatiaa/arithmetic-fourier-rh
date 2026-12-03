"""Verify Nucleus independent replay of LIU_TIER_A_20261203 against Membrane receipts,
verify unified 26-module Tier B check, audit immutability of all 9 prior manifests,
and generate/verify SHA256SUMS.txt."""

from pathlib import Path
import hashlib
import re

d = Path(__file__).resolve().parent
ws = d.parent

nuc_base = (d / "NUCLEUS_TIER_A_BASE_REPLAY.txt").read_bytes()
mem_base = (ws / "LIU_TIER_A_20261203" / "MEMBRANE_BASE_REPLAY.txt").read_bytes()
nuc_rep = (d / "NUCLEUS_TIER_A_REPLAY.txt").read_bytes()
mem_rep = (ws / "LIU_TIER_A_20261203" / "MEMBRANE_REPLAY.txt").read_bytes()

print(
    f"BASE_REPLAY_CONCORDANCE: byte_identical={nuc_base == mem_base} "
    f"nuc={hashlib.sha256(nuc_base).hexdigest()} mem={hashlib.sha256(mem_base).hexdigest()}"
)
print(
    f"FINISH_REPLAY_CONCORDANCE: byte_identical={nuc_rep == mem_rep} "
    f"nuc={hashlib.sha256(nuc_rep).hexdigest()} mem={hashlib.sha256(mem_rep).hexdigest()}"
)

nuc_rep_txt = nuc_rep.decode("utf-8")
tier_a_passes = re.findall(r"^Kernel replay PASS (\S+)$", nuc_rep_txt, re.M)
tier_a_axioms = re.findall(r"^Axiom audit PASS (\d+)$", nuc_rep_txt, re.M)
print(f"TIER_A_GATES: kernel_passes={len(tier_a_passes)}, axiom_audit={tier_a_axioms}")
assert len(tier_a_passes) == 25 and tier_a_axioms == ["35"]

chk_txt = (d / "UNIFIED_26MOD_TIER_B_CHECK.txt").read_text(encoding="utf-8")
tier_b_lean = (ws / "RH_LIU_TIER_B_MECHANISMS_v0_1_20261203" / "LiuTierBMechanisms.lean").read_bytes()
tier_b_hash = hashlib.sha256(tier_b_lean).hexdigest()
assert f"{tier_b_hash}  LiuTierBMechanisms.lean" in chk_txt, "LiuTierBMechanisms.lean hash missing"
ax_lines = re.findall(
    r"^'(LiuTierBMechanisms\.[^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    chk_txt,
    re.M,
)
assert len(ax_lines) == 6, ax_lines
for _, ax in ax_lines:
    assert {a.strip() for a in ax.split(",") if a.strip()} <= {"propext", "Classical.choice", "Quot.sound"}, ax
assert "Kernel replay PASS LiuTierBMechanisms" in chk_txt
print(f"UNIFIED_TIER_B_GATES: source_sha256={tier_b_hash}, axiom_decls={len(ax_lines)}, kernel_pass=True")

for rel in [
    "RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202/SHA256SUMS.txt",
    "RH_LIU_PROP5_1_PROP22_1_BRIDGE_v0_1_20261202/SHA256SUMS.txt",
    "RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/SHA256SUMS.txt",
    "RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/SHA256SUMS.txt",
    "RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/SHA256SUMS.txt",
    "RH_LIU_SCALE_BUDGET_AUDIT_v0_1_20261203/SHA256SUMS.txt",
    "LIU_PARTS_II_V_MEMBRANE_20261203/SHA256SUMS.txt",
    "LIU_TIER_A_20261203/SHA256SUMS.txt",
    "RH_LIU_TIER_B_MECHANISMS_v0_1_20261203/SHA256SUMS.txt",
]:
    sf = ws / rel
    errs = 0
    cnt = 0
    for l in sf.read_text(encoding="utf-8").splitlines():
        if not l.strip():
            continue
        h, fn = l.split(None, 1)
        cnt += 1
        if hashlib.sha256((sf.parent / fn).read_bytes()).hexdigest() != h:
            errs += 1
    print(f"IMMUTABLE {rel}: {cnt} entries, {errs} errors")
    assert errs == 0

print("=== CURRENT FILES ===")
entries = []
for p in sorted(d.rglob("*")):
    if p.is_file() and p.name != "SHA256SUMS.txt":
        b = p.read_bytes()
        rel = p.relative_to(d).as_posix()
        nlines = len(b.decode("utf-8", errors="replace").splitlines())
        h = hashlib.sha256(b).hexdigest()
        entries.append((h, rel, len(b)))
        print(f"{rel} | {len(b)} B | {nlines} lines | {h}")

sums_path = d / "SHA256SUMS.txt"
sums_path.write_text("".join(f"{h}  {rel}\n" for h, rel, _ in entries), encoding="utf-8")
errs = 0
checked = 0
for line in sums_path.read_text(encoding="utf-8").splitlines():
    h, rel = line.split(None, 1)
    checked += 1
    if hashlib.sha256((d / rel).read_bytes()).hexdigest() != h:
        errs += 1
print(
    f"SHA256SUMS.txt verified: {checked} entries, {errs} errors | "
    f"{sums_path.stat().st_size} B | {hashlib.sha256(sums_path.read_bytes()).hexdigest()}"
)
assert errs == 0
