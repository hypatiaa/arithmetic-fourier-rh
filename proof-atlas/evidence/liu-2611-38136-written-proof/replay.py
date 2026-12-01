"""Compile Baiying Liu bridge Lean modules anew, check axioms, and kernel-replay each module."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

src = Path(__file__).resolve().parent
default_packages = src.parent / "rule30_prize_research_2026_10_26" / "Rule30PrizeKit" / ".lake" / "packages"
packages = Path(os.environ.get("MATHLIB_PACKAGES", default_packages))
bin_dir = Path(os.environ.get("LEAN_BINDIR", Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin"))

pin = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True).strip()
assert pin == "56a005855ea17e0b0958f73ec801ae140b0a1679", pin
print("Mathlib", pin, flush=True)

verified_build = Path(os.environ.get("VERIFIED_BUILD", src.parent / "CONDUCTOR_BRIDGE_B1_ASTRA_20261128" / ".build"))
verified_file = verified_build / "Verified.olean"
verified_digest = hashlib.sha256(verified_file.read_bytes()).hexdigest()
assert verified_digest == "34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649", verified_digest
print("Imported Verified.olean", verified_digest, flush=True)

modules = sys.argv[1:] or [
    "CyclotomicFibreReduction",
    "CovolumeCancellation",
    "OneSidedMellinBridge",
]

with tempfile.TemporaryDirectory() as tmp:
    build = Path(tmp)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(
            map(str, [build, verified_build, *packages.glob("*/.lake/build/lib/lean")])
        ),
    )

    def run(exe: str, *args: str) -> str:
        name = exe + (".exe" if os.name == "nt" else "")
        result = subprocess.run(
            [bin_dir / name, *args],
            cwd=build,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
        )
        print(result.stdout, end="", flush=True)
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

    audits = []
    for mod in modules:
        path = build / (mod + ".lean")
        shutil.copyfile(src / path.name, path)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        print("Compiling", mod, digest, flush=True)
        run("lean", "-j2", "-DwarningAsError=true", "-o", mod + ".olean", path.name)
        code = path.read_text(encoding="utf-8")
        ns = re.search(r"^namespace ([\w.]+)", code, re.M)[1]
        names = re.findall(r"^(?:noncomputable\s+)?(?:theorem|lemma)\s+(\w+)", code, re.M)
        assert names, mod
        audits.extend(ns + "." + n for n in names)

    (build / "Audit.lean").write_text(
        "".join("import " + m + "\n" for m in modules)
        + "".join("#print axioms " + n + "\n" for n in audits),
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
    print("Axiom audit PASS", len(audits), flush=True)
    run("lean", "-j2", "--run", "CheckModules.lean", *modules)
