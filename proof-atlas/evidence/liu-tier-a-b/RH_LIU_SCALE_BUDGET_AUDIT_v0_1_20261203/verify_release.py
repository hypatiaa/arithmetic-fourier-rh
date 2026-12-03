"""Verify local SHA-256 concordance against REPLAY.txt, immutability of all five prior
releases, exact metrics, and generate/verify SHA256SUMS.txt."""

from pathlib import Path
import hashlib
import re

d = Path(__file__).resolve().parent
ws = d.parent

rep = (d / "REPLAY.txt").read_text(encoding="utf-8")
checks = []
for line in rep.splitlines():
    m = re.match(r"^Compiled dependency \S+ \((\S+)\) ([0-9a-f]{64})$", line)
    if m:
        checks.append((ws / m[1], m[2]))
    m = re.match(r"^Compiled v0_5 module (\S+) ([0-9a-f]{64})$", line)
    if m:
        checks.append((ws / "RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202" / f"{m[1]}.lean", m[2]))
    m = re.match(r"^Compiled upstream span \S+ \((\S+)\) ([0-9a-f]{64})$", line)
    if m:
        checks.append((ws / m[1], m[2]))
    m = re.match(r"^Compiled upstream bridge \S+ \((\S+)\) ([0-9a-f]{64})$", line)
    if m:
        checks.append((ws / m[1], m[2]))
    m = re.match(r"^Compiled upstream deep \S+ \((\S+)\) ([0-9a-f]{64})$", line)
    if m:
        checks.append((ws / m[1], m[2]))
    m = re.match(r"^Compiled upstream padic \S+ \((\S+)\) ([0-9a-f]{64})$", line)
    if m:
        checks.append((ws / m[1], m[2]))
    m = re.match(r"^Compiled upstream symmetry \S+ \((\S+)\) ([0-9a-f]{64})$", line)
    if m:
        checks.append((ws / m[1], m[2]))
    m = re.match(r"^Compiling budget module (\S+) ([0-9a-f]{64})$", line)
    if m:
        checks.append((d / f"{m[1]}.lean", m[2]))
    m = re.match(r"^Imported Verified\.olean ([0-9a-f]{64})$", line)
    if m:
        checks.append((ws / "CONDUCTOR_BRIDGE_B1_ASTRA_20261128/.build/Verified.olean", m[1]))

bad = [
    (str(p), hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None, h)
    for p, h in checks
    if not p.exists() or hashlib.sha256(p.read_bytes()).hexdigest() != h
]
print(f"REPLAY_CONCORDANCE: checked={len(checks)}, mismatches={len(bad)}")
assert len(checks) == 31 and not bad, bad

passes = re.findall(r"^Kernel replay PASS (\S+)$", rep, re.M)
axioms = re.findall(r"^Axiom audit PASS (\d+)$", rep, re.M)
print(f"REPLAY_GATES: kernel_passes={len(passes)}, axiom_audit={axioms}")
assert len(passes) == 23 and axioms == ["6"]

for rel in [
    "RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202/SHA256SUMS.txt",
    "RH_LIU_PROP5_1_PROP22_1_BRIDGE_v0_1_20261202/SHA256SUMS.txt",
    "RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/SHA256SUMS.txt",
    "RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/SHA256SUMS.txt",
    "RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/SHA256SUMS.txt",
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

decls = re.findall(
    r"^(?:noncomputable\s+)?(?:theorem|lemma|def)\s+(\w+)",
    (d / "LiuScaleBudgetFeasibility.lean").read_text(encoding="utf-8"),
    re.M,
)
print(f"LiuScaleBudgetFeasibility decls ({len(decls)}): {decls}")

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
