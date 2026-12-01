"""Compile the RH Liu-Sernau & Square-Root Cancellation Lean 4.35.0 assembly anew,
audit axioms on all assembly theorems, run LeanChecker kernel replay, and write REPLAY.txt."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

src = Path(__file__).resolve().parent
workspace = src.parent
default_packages = workspace / "rule30_prize_research_2026_10_26" / "Rule30PrizeKit" / ".lake" / "packages"
packages = Path(os.environ.get("MATHLIB_PACKAGES", default_packages))
bin_dir = Path(os.environ.get("LEAN_BINDIR", Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin"))
verified_build = Path(os.environ.get("VERIFIED_BUILD", workspace / "CONDUCTOR_BRIDGE_B1_ASTRA_20261128" / ".build"))

pin = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True).strip()
assert pin == "56a005855ea17e0b0958f73ec801ae140b0a1679", pin

verified_file = verified_build / "Verified.olean"
verified_digest = hashlib.sha256(verified_file.read_bytes()).hexdigest()
assert verified_digest == "34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649", verified_digest

deps = [
    ("CyclotomicFibreReduction", workspace / "BAI_YING_LIU_2611_38136_LEAN_20261201" / "CyclotomicFibreReduction.lean"),
    ("CovolumeCancellation", workspace / "BAI_YING_LIU_2611_38136_LEAN_20261201" / "CovolumeCancellation.lean"),
    ("OneSidedMellinBridge", workspace / "BAI_YING_LIU_2611_38136_LEAN_20261201" / "OneSidedMellinBridge.lean"),
    ("PrimeSwitch", workspace / "PRIME_SWITCH_LEAN_20261201" / "PrimeSwitch.lean"),
    ("QuotientInterior", workspace / "PRIME_SWITCH_LEAN_20261201" / "QuotientInterior.lean"),
    ("FiniteHurstTransfer", workspace / "PRIME_SWITCH_LEAN_20261201" / "FiniteHurstTransfer.lean"),
    ("CrystalBridge", workspace / "RH_AND_ALLCHI_CRYSTAL_BRIDGE_LEAN_v0_1_20261127" / "CrystalBridge.lean"),
]

default_modules = [
    "LiuSpineHoles",
    "SquareRootCancellationRoutes",
    "MainAssembly",
    "PatchWorkspace",
    "PartVIClosure",
    "EllipticPrimeRoles",
    "PartVIMellinAndBox",
]
modules = sys.argv[1:] or default_modules

lines = []


def log(msg: str) -> None:
    print(msg, flush=True)
    lines.append(msg)


log(f"Mathlib {pin}")
log(f"Imported Verified.olean {verified_digest}")

with tempfile.TemporaryDirectory() as tmp:
    build = Path(tmp)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(
            map(str, [build, verified_build, *packages.glob("*/.lake/build/lib/lean")])
        ),
    )

    def run(exe: str, *args: str, quiet_stdout: bool = False) -> str:
        name = exe + (".exe" if os.name == "nt" else "")
        result = subprocess.run(
            [bin_dir / name, *args],
            cwd=build,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
        )
        if result.stdout and not quiet_stdout:
            for out_line in result.stdout.splitlines():
                log(out_line)
        if result.returncode != 0:
            if quiet_stdout and result.stdout:
                print(result.stdout, flush=True)
            result.check_returncode()
        return result.stdout

    run("lean", "--version")
    checker = (bin_dir.parent / "src/lean/LeanChecker.lean").read_text(encoding="utf-8")
    driver = checker[: checker.index("unsafe def replayFromFresh")] + """
unsafe def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for mod in modules do
    replayFromImports mod.toName
    IO.println s!"Kernel replay PASS {mod}"
"""
    (build / "CheckModules.lean").write_text(driver, encoding="utf-8")

    for dep_name, dep_path in deps:
        assert dep_path.exists(), dep_path
        target = build / f"{dep_name}.lean"
        shutil.copyfile(dep_path, target)
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        rel = dep_path.relative_to(workspace).as_posix()
        log(f"Compiled dependency {dep_name} ({rel}) {digest}")
        run("lean", "-j2", "-o", f"{dep_name}.olean", target.name, quiet_stdout=True)

    audits = []
    for mod in modules:
        path = build / f"{mod}.lean"
        shutil.copyfile(src / path.name, path)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        log(f"Compiling {mod} {digest}")
        run("lean", "-j2", "-DwarningAsError=true", "-o", f"{mod}.olean", path.name)
        code = path.read_text(encoding="utf-8")
        ns = re.search(r"^namespace ([\w.]+)", code, re.M)[1]
        names = re.findall(r"^(?:noncomputable\s+)?(?:theorem|lemma)\s+(\w+)", code, re.M)
        assert names, mod
        audits.extend(ns + "." + n for n in names)

    (build / "Audit.lean").write_text(
        "".join(f"import {m}\n" for m in modules)
        + "".join(f"#print axioms {n}\n" for n in audits),
        encoding="utf-8",
    )
    audit = run("lean", "-j2", "Audit.lean")
    for n in audits:
        pat = re.escape("'" + n + "'") + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        m = re.search(pat, audit)
        assert m and {a.strip() for a in (m[1] or "").split(",") if a.strip()} <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }, n
    log(f"Axiom audit PASS {len(audits)}")
    run("lean", "-j2", "--run", "CheckModules.lean", *modules)

if modules == default_modules:
    (src / "REPLAY.txt").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote REPLAY.txt ({(src / 'REPLAY.txt').stat().st_size} B)")
