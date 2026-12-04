"""Compile RH_LIU_SCALE_BUDGET_AUDIT_v0_1_20261203 cleanly on pinned Lean 4.35.0,
audit axioms on all new declarations, run LeanChecker kernel replay on all 23 modules,
and write REPLAY.txt."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

src = Path(__file__).resolve().parent
workspace = src.parent
default_packages = workspace / "rule30_prize_research_2026_10_26" / "Rule30PrizeKit" / ".lake" / "packages"
packages = Path(os.environ.get("MATHLIB_PACKAGES", default_packages))
bin_dir = Path(os.environ.get("LEAN_BINDIR", Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin"))
verified_build = Path(os.environ.get("VERIFIED_BUILD", workspace / "CONDUCTOR_BRIDGE_B1_ASTRA_20261128" / ".build"))
v05_dir = workspace / "RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202"
span_file = workspace / "LIU_PROP5_1_SPAN_20261202" / "LiuSpan.lean"
bridge_dir = workspace / "RH_LIU_PROP5_1_PROP22_1_BRIDGE_v0_1_20261202"
deep_dir = workspace / "RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203"
padic_dir = workspace / "RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203"
sym_dir = workspace / "RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203"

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

v05_modules = [
    "LiuSpineHoles",
    "SquareRootCancellationRoutes",
    "MainAssembly",
    "PatchWorkspace",
    "PartVIClosure",
    "EllipticPrimeRoles",
    "PartVIMellinAndBox",
    "PartVIAnalyticBridge",
    "PartVIProp46_2_Theta",
    "PartVIProp46_2_ThreeLines",
    "PartVIProp46_2_MeanSquare",
    "PartVIProp46_2",
    "PartVIDirichletAP",
    "PartIItoVInterface",
]

bridge_modules = [
    ("LiuMomentBridge", "b5c431b9cee3ea681ed83a1594fd5153a6ae60be6db9061983aa88111a610c92"),
    ("Prop22_1Bridge", "c21678eefcb035a750227e94211be942c234d7ec73de1fe64ee03165ba3d7694"),
]

deep_modules = [
    ("LiuSiegelWeilLocal", "94fd7d6ac4d5ef54aa72804c1d86b5dcafaf67329003bcfcedde9c1aee618346"),
    ("LiuProp9_4DiscreteSeries", "b1ab67231232ec6ad37a7a6b8050fea668014f83ff72c9d00957e116ad9f980d"),
    ("Prop7_10Normalization", "f2de030bd888f2b9a1591423c5b8722fcfa149bfc2ed91d4cf4da8302cfb2493"),
]

padic_modules = [
    ("LiuPadicCartanLocal", "65e8636f3e635eb6a4a9d03a67c3f63afac44a6681cc766544e6314c3c9211b5"),
]

sym_modules = [
    ("LiuOperatorSymmetry", "676faaf14da4ae1f6bbfd2ca35cc1bd47ea242a639d6f23de4c3bfec42c08007"),
]

budget_modules = ["LiuScaleBudgetFeasibility"]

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
        PATH=os.pathsep.join([str(bin_dir), os.environ.get("PATH", "")]),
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

    log(run("lean", "--version").strip())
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
        run("lean", "-j6", "-o", f"{dep_name}.olean", target.name, quiet_stdout=True)

    for mod in v05_modules:
        src_path = v05_dir / f"{mod}.lean"
        assert src_path.exists(), src_path
        target = build / f"{mod}.lean"
        shutil.copyfile(src_path, target)
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        log(f"Compiled v0_5 module {mod} {digest}")
        run("lean", "-j6", "-DwarningAsError=true", "-o", f"{mod}.olean", target.name, quiet_stdout=True)

    assert span_file.exists(), span_file
    span_target = build / "LiuSpan.lean"
    shutil.copyfile(span_file, span_target)
    span_digest = hashlib.sha256(span_target.read_bytes()).hexdigest()
    assert span_digest == "4c3f76fb085838664141cfd8e170d2a699401061d5ab99e75d3e430d7b35dcd0", span_digest
    log(f"Compiled upstream span LiuSpan (LIU_PROP5_1_SPAN_20261202/LiuSpan.lean) {span_digest}")
    run("lean", "-j6", "-DwarningAsError=true", "-o", "LiuSpan.olean", "LiuSpan.lean", quiet_stdout=True)

    for mod, expected_digest in bridge_modules:
        src_path = bridge_dir / f"{mod}.lean"
        assert src_path.exists(), src_path
        target = build / f"{mod}.lean"
        shutil.copyfile(src_path, target)
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        assert digest == expected_digest, f"{mod}: {digest} != {expected_digest}"
        log(f"Compiled upstream bridge {mod} (RH_LIU_PROP5_1_PROP22_1_BRIDGE_v0_1_20261202/{mod}.lean) {digest}")
        run("lean", "-j6", "-DwarningAsError=true", "-o", f"{mod}.olean", target.name, quiet_stdout=True)

    for mod, expected_digest in deep_modules:
        src_path = deep_dir / f"{mod}.lean"
        assert src_path.exists(), src_path
        target = build / f"{mod}.lean"
        shutil.copyfile(src_path, target)
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        assert digest == expected_digest, f"{mod}: {digest} != {expected_digest}"
        log(f"Compiled upstream deep {mod} (RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/{mod}.lean) {digest}")
        run("lean", "-j6", "-DwarningAsError=true", "-o", f"{mod}.olean", target.name, quiet_stdout=True)

    for mod, expected_digest in padic_modules:
        src_path = padic_dir / f"{mod}.lean"
        assert src_path.exists(), src_path
        target = build / f"{mod}.lean"
        shutil.copyfile(src_path, target)
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        assert digest == expected_digest, f"{mod}: {digest} != {expected_digest}"
        log(f"Compiled upstream padic {mod} (RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203/{mod}.lean) {digest}")
        run("lean", "-j6", "-DwarningAsError=true", "-o", f"{mod}.olean", target.name, quiet_stdout=True)

    for mod, expected_digest in sym_modules:
        src_path = sym_dir / f"{mod}.lean"
        assert src_path.exists(), src_path
        target = build / f"{mod}.lean"
        shutil.copyfile(src_path, target)
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        assert digest == expected_digest, f"{mod}: {digest} != {expected_digest}"
        log(f"Compiled upstream symmetry {mod} (RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/{mod}.lean) {digest}")
        run("lean", "-j6", "-DwarningAsError=true", "-o", f"{mod}.olean", target.name, quiet_stdout=True)

    audits = []
    for mod in budget_modules:
        path = build / f"{mod}.lean"
        shutil.copyfile(src / path.name, path)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        log(f"Compiling budget module {mod} {digest}")
        run("lean", "-j6", "-DwarningAsError=true", "-o", f"{mod}.olean", path.name)
        code = path.read_text(encoding="utf-8")
        ns = re.search(r"^namespace ([\w.]+)", code, re.M)[1]
        names = re.findall(r"^(?:noncomputable\s+)?(?:theorem|lemma|def)\s+(\w+)", code, re.M)
        assert names, mod
        audits.extend(ns + "." + n for n in names)

    (build / "Audit.lean").write_text(
        "".join(f"import {m}\n" for m in budget_modules)
        + "".join(f"#print axioms {n}\n" for n in audits),
        encoding="utf-8",
    )
    audit = run("lean", "-j6", "Audit.lean")
    for n in audits:
        pat = re.escape("'" + n + "'") + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        m = re.search(pat, audit)
        assert m and {a.strip() for a in (m[1] or "").split(",") if a.strip()} <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }, n
    log(f"Axiom audit PASS {len(audits)}")
    run(
        "lean",
        "-j2",
        "--run",
        "CheckModules.lean",
        *v05_modules,
        "LiuSpan",
        *[m for m, _ in bridge_modules],
        *[m for m, _ in deep_modules],
        *[m for m, _ in padic_modules],
        *[m for m, _ in sym_modules],
        *budget_modules,
    )

out = src / "REPLAY.txt"
out.write_text("\n".join(lines) + "\n", encoding="utf-8")
log(f"Wrote {out.name} ({out.stat().st_size} B)")
