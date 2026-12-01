#!/usr/bin/env python3
"""Build and check the FVLT R5 bridge against the bounded Mercuri–Mehta certificate."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
ZETA_PIN = "af5c233dc3916fb515e39cd8c3902b1c7615c2bf"
MATHLIB_PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ARITHMETIC_FILES = (
    ("Verified", "297cc74563e151ea7bdf7732a6bd2da0898e6444b890e2a5754c30881084b536"),
    ("CoherentEnergyMeasure", "581ccf729cf074c0ed39af0123c74fd54976f4ae24b05116440ea1b0c556a903"),
    ("CoherentEnergyRHBridge", "572e70e7a35210f81b1ccdc4b06467179cbed5959f0f61d0fe2d58c70c1b070f"),
)
FVLT_FILES = (
    ("CoherentEnergyRadiusMeasure", "761f8daa7723f179ca9d1444c1d9329a59481f04fb25417bb839ad3aec9802f1"),
    ("CoherentEnergySigmaBridge", "198f220f974f89393e6c41b74953c3b6b96ad96397389d0f68e146292f7b8a5d"),
    ("CoherentEnergyReflectionStrip", "ee120e01db606adf462a359049ed835bbc51c3384e96c1728a342f230c1d938b"),
    ("CoherentEnergyRotatedCentre", "ad50f8f289a23728fe0e81e3c2f26ac0e06f0e8be9703dfd36ac6ecf28298e9f"),
    ("R5SimpleZeroResonance", "c159294b9bff45f6548fd84e145f20daffab6074a5546b287d6ce02dc4fc1355"),
)
BRIDGE_MODULES = ("R5MeromorphicOrderBridge", "R5CertifiedHeight10011")
REPLAY_MODULES = ("Zeta.Main", "R5SimpleZeroResonance", *BRIDGE_MODULES)


def fetch_output(command, *, cwd, env=None):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True, encoding="utf-8").strip()


def check_git_pin(checkout, expected):
    actual = fetch_output(["git", "rev-parse", "HEAD"], cwd=checkout)
    if actual != expected:
        raise ValueError(f"{checkout.name} revision {actual} != {expected}")


def copy_sources(directory, files, build):
    for module, expected in files:
        source = directory / f"{module}.lean"
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        if digest != expected:
            raise ValueError(f"Wrong source digest for {source.name}: {digest}")
        print(f"Source SHA-256 {source.name} {digest}", flush=True)
        shutil.copyfile(source, build / source.name)


def audit_results(output):
    all_names = (
        "Zeta.riemannHypothesisUpTo_10011",
        "Zeta.simpleZerosUpTo_10011",
        "RHConnections.R5CertifiedHeight.deriv_ne_zero_of_meromorphicOrderAt_eq_one",
        "RHConnections.R5CertifiedHeight.rotation_eq_of_re_eq_half",
        "RHConnections.R5CertifiedHeight.energy_limsup_of_order_one",
        "RHConnections.R5CertifiedHeight.zero_on_line_and_order_one_10011",
        "RHConnections.R5CertifiedHeight.energy_limsup_10011",
    )
    for name in all_names:
        report = re.search(
            r"'" + re.escape(name) +
            r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            output,
        )
        if report is None:
            raise ValueError(f"Missing axiom report for {name}")
        if report[1] and not set(re.split(r",\s*", report[1])) <= STANDARD_AXIOMS:
            raise ValueError(f"Unexpected axioms for {name}: {report[1]}")


def kernel_replay(lean, prefix, build, env):
    checker = (prefix / "src/lean/LeanChecker.lean").read_text(encoding="utf-8")
    replay_code = checker.split("unsafe def replayFromFresh", 1)[0]
    driver = """
unsafe def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for mod in modules do
    replayFromImports mod.toName
    IO.println s!"Kernel replay PASS {mod}"
"""
    (build / "CheckModules.lean").write_text(replay_code + driver, encoding="utf-8")
    subprocess.run([lean, "-j1", "--run", "CheckModules.lean", *REPLAY_MODULES],
                   cwd=build, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zeta", type=Path, help="Mercuri–Mehta checkout at the v1-1e4 commit")
    parser.add_argument("arithmetic_fourier", type=Path, help="arithmetic–Fourier RH checkout")
    parser.add_argument("fvlt", type=Path, help="FVLT checkout containing the energy extensions")
    parser.add_argument("--build-certificate", action="store_true",
                        help="build the public Zeta.Main certificate before checking the bridge")
    args = parser.parse_args()
    zeta, arithmetic, fvlt = (path.resolve() for path in
                             (args.zeta, args.arithmetic_fourier, args.fvlt))
    check_git_pin(zeta, ZETA_PIN)
    manifest = json.loads((zeta / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
    if mathlib["rev"] != MATHLIB_PIN:
        raise ValueError("Unexpected Mathlib manifest pin")
    print(f"Zeta certificate source {ZETA_PIN}\nMathlib {MATHLIB_PIN}", flush=True)
    version = fetch_output(["lake", "env", "lean", "--version"], cwd=zeta)
    if "version 4.35.0," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    print(version, flush=True)
    prefix = Path(fetch_output(["lake", "env", "lean", "--print-prefix"], cwd=zeta))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if args.build_certificate:
        subprocess.run(["lake", "build", "Zeta.Main"], cwd=zeta, check=True)
    check_git_pin(zeta / ".lake/packages/mathlib", MATHLIB_PIN)
    if not (zeta / ".lake/build/lib/lean/Zeta/Main.olean").is_file():
        raise FileNotFoundError("Build Zeta.Main or pass --build-certificate.")

    lake_path = fetch_output(["lake", "env", sys.executable, "-c",
                              "import os; print(os.environ['LEAN_PATH'])"], cwd=zeta)
    lake_path = [str((zeta / path).resolve()) for path in lake_path.split(os.pathsep) if path]
    with tempfile.TemporaryDirectory(prefix="r5-certified-height-") as directory:
        build = Path(directory)
        copy_sources(arithmetic, ARITHMETIC_FILES, build)
        copy_sources(fvlt / "Lean/projects/energy-extensions", FVLT_FILES, build)
        for module in (*BRIDGE_MODULES, "AxiomAudit"):
            shutil.copyfile(ROOT / f"{module}.lean", build / f"{module}.lean")
        lean_path = os.pathsep.join([str(build), *lake_path])
        execution_path = os.pathsep.join((str(lean.parent), os.environ["PATH"]))
        env = dict(os.environ, LEAN_PATH=lean_path, LEAN_NUM_THREADS="1", PATH=execution_path)
        lean_options = ["-j1", "-DmaxHeartbeats=800000", "-DwarningAsError=true"]
        import_modules = [module for module, _ in (*ARITHMETIC_FILES, *FVLT_FILES)]
        for module in (*import_modules, *BRIDGE_MODULES):
            print(f"Elaborating {module}", flush=True)
            subprocess.run([lean, *lean_options, "-o", f"{module}.olean", f"{module}.lean"],
                           cwd=build, env=env, check=True)
        audit = fetch_output([lean, *lean_options, "AxiomAudit.lean"], cwd=build, env=env)
        print(audit, flush=True)
        audit_results(audit)
        kernel_replay(lean, prefix, build, env)


if __name__ == "__main__":
    main()
