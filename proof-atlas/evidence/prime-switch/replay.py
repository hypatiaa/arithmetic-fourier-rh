"""Compile the source anew, check its axioms, and kernel-replay each module."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

src = Path(__file__).resolve().parent
default = src / ".lake/packages"
packages = Path(os.environ.get("MATHLIB_PACKAGES", default))
bin_dir = Path(os.environ.get("LEAN_BINDIR", Path.home() /
    ".elan/toolchains/leanprover--lean4---v4.35.0/bin"))
pin = subprocess.check_output(["git", "-C", packages/"mathlib", "rev-parse", "HEAD"], text=True).strip()
assert pin == "56a005855ea17e0b0958f73ec801ae140b0a1679", pin
print("Mathlib", pin, flush=True)
upstream = {
    "DiamondWindow": src / "upstream/DiamondWindow.lean",
    "FactorSearch": src / "upstream/FactorSearch.lean",
    "FourierHelix": src / "upstream/FourierHelix.lean",
}
modules = sys.argv[1:] or ["PrimeSwitch", "SwitchGrowth", "RatioPair", "LargePairBoundary",
                            "DiamondWindow", "ClippedEdge", "FactorSearch", "FourierHelix",
                            "OracleAtoms", "SpinReadout", "GearboxPair", "PrimeOrder"]
with tempfile.TemporaryDirectory() as tmp:
    build = Path(tmp)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *packages.glob("*/.lake/build/lib/lean")])))
    def run(exe, *args):
        name = exe + (".exe" if os.name == "nt" else "")
        result = subprocess.run([bin_dir/name, *args], cwd=build, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout
    run("lean", "--version")
    # The stock CLI enumerates every olean on the path for every module.
    # Use its exact replayFromImports implementation with known module names.
    checker = (bin_dir.parent/"src/lean/LeanChecker.lean").read_text(encoding="utf-8")
    driver = checker[:checker.index("unsafe def replayFromFresh")] + """
unsafe def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for mod in modules do
    replayFromImports mod.toName
    IO.println s!"Kernel replay PASS {mod}"
"""
    (build/"CheckModules.lean").write_text(driver, encoding="utf-8")
    audits = []
    for mod in modules:
        path = build/(mod+".lean")
        shutil.copyfile(upstream.get(mod, src/path.name), path)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        print("Compiling", mod, digest, flush=True)
        run("lean", "-j2", "-DwarningAsError=true", "-o", mod+".olean", path.name)
        code = path.read_text(encoding="utf-8")
        ns = re.search(r"^namespace ([\w.]+)", code, re.M)[1]
        names = re.findall(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma)\s+(\w+)", code, re.M)
        assert names, mod
        if mod == "FourierHelix":
            first = code.split("namespace Oracle")[0]
            top = re.findall(r"^theorem\s+(\w+)", first, re.M)
            audits.extend(ns+"."+("" if n in top else "Oracle.")+n for n in names)
        else:
            audits.extend(ns+"."+n for n in names)
    (build/"Audit.lean").write_text("".join("import "+m+"\n" for m in modules) +
        "".join("#print axioms "+n+"\n" for n in audits), encoding="utf-8")
    audit = run("lean", "-j2", "Audit.lean")
    for n in audits:
        pat = re.escape("'"+n+"'")+r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        m = re.search(pat, audit)
        assert m and set(filter(None,(m[1] or "").split(", "))) <= {"propext","Classical.choice","Quot.sound"}, n
    print("Axiom audit PASS", len(audits), flush=True)
    run("lean", "-j2", "--run", "CheckModules.lean", *modules)
