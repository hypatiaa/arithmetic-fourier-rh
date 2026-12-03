"""Build and check the 25 Lean modules in the Liu Tier A bundle."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
VERIFIED = "34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649"
PARTS = {
    "LiuCompletionSupport": ("LiuCompletionSupport", "LiuPrimeWeights", "LiuSemilinearAdapter"),
    "LiuClearingMatrix": ("LiuClearingMatrix", "LiuMixedArchEmbedding", "LiuMixedGramProduct",
                          "LiuRowGaugeAdapter", "LiuTupleCompletionAdapter"),
}
EXTRA = {part for name, parts in PARTS.items() for part in parts if part != name}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^import\s+([^\n]+)\n", re.M)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def emit_modules(output):
    """Assemble the reviewed sections into the two new compilation units."""
    output.mkdir(parents=True, exist_ok=True)
    for name, parts in PARTS.items():
        imports, bodies = {}, []
        for part in parts:
            source = ROOT / (part + ".lean")
            contents = source.read_text(encoding="utf-8")
            # Ignore the local imports supplied by earlier sections of these units.
            imports.update((imp, None) for imp in IMPORT.findall(contents)
                           if imp not in EXTRA and imp != name)
            body = IMPORT.sub("", contents).lstrip("\n")
            bodies.append(f"-- Source section: {source.name}\n{body.rstrip()}\n")
        source = "\n".join(f"import {imp}" for imp in imports) + "\n\n" + "\n".join(bodies)
        path = output / (name + ".lean")
        path.write_bytes(source.encode("utf-8"))


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=("all", "base", "finish", "sources"), default="all")
    parser.add_argument("--build-dir", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    build = args.build_dir.resolve()
    if args.phase == "sources":
        emit_modules(ROOT / "assembled")
        return
    if args.phase in {"all", "base"} and build.exists() and any(build.iterdir()):
        raise SystemExit("Choose an empty build directory for a from-source replay.")
    build.mkdir(parents=True, exist_ok=True)

    packages = Path(os.environ["MATHLIB_PACKAGES"]).resolve()
    verified = Path(os.environ["VERIFIED_BUILD"]).resolve()
    bin_dir = Path(os.environ.get("LEAN_BINDIR", Path.home() / ".elan" / "toolchains" /
                                  "leanprover--lean4---v4.35.0" / "bin")).resolve()
    assert subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"],
                                   text=True).strip() == MATHLIB
    assert digest(verified / "Verified.olean") == VERIFIED
    ledger = build / ("BASE_REPLAY.txt" if args.phase == "base" else "REPLAY.txt")
    env = dict(os.environ, PATH=os.pathsep.join((str(bin_dir), os.environ.get("PATH", ""))),
               LEAN_PATH=os.pathsep.join(map(str, (build, verified,
                                                   *packages.glob("*/.lake/build/lib/lean")))))

    def log(message):
        print(message, flush=True)
        with ledger.open("a", encoding="utf-8", newline="\n") as file:
            file.write(message + "\n")

    def run(*argv, log_output=True):
        name, *rest = argv
        exe = bin_dir / (name + (".exe" if os.name == "nt" else ""))
        windows = os.name == "nt"
        if windows:
            rest = ["-j1" if item == "-j2" else item for item in rest]
        attempts = 3 if windows else 1
        for attempt in range(attempts):
            result = subprocess.run([exe, *rest], cwd=build, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            if (not result.returncode or "failed to read file" not in result.stdout or
                    ".olean.private" not in result.stdout or attempt == attempts - 1):
                break
            log(f"Retrying after a Windows private-region read error ({attempt + 1}/{attempts - 1})")
        if (log_output or result.returncode) and result.stdout:
            log(result.stdout.rstrip())
        result.check_returncode()
        return result.stdout

    ledger.write_bytes(b"")
    log(run("lean", "--version", log_output=False).strip())
    log(f"Mathlib {MATHLIB}")
    log(f"Verified.olean {VERIFIED}")
    entries = json.loads((ROOT / "UPSTREAM.json").read_text(encoding="utf-8"))
    assert len(entries) == 30 and sum(e["core"] for e in entries) == 23
    for entry in entries:
        name = entry["module"]
        path = ROOT / "upstream" / entry["path"]
        assert digest(path) == entry["sha256"], path
        target = build / f"{name}.lean"
        if args.phase == "finish":
            assert digest(target) == entry["sha256"], target
            assert (build / f"{name}.olean").is_file(), name
            log(f"Checked staged source {name} {entry['sha256']}")
        else:
            shutil.copyfile(path, target)
            log(f"Compiling source {name} {entry['sha256']}")
            run("lean", "-j2", "-DwarningAsError=true", "-o", f"{name}.olean", target.name,
                log_output=False)
    if args.phase == "base":
        return

    emit_modules(ROOT / "assembled")
    audit_names = []
    audit_file = build / "TierAAudit.lean"
    for name in PARTS:
        path = ROOT / "assembled" / f"{name}.lean"
        assert not re.search(r"\b(?:sorry|admit)\b|^\s*axiom\s", path.read_text(encoding="utf-8"), re.M)
        shutil.copyfile(path, build / path.name)
        log(f"Compiling adapter source {name} {digest(path)}")
        output = run("lean", "-j2", "-DwarningAsError=true", "-o", f"{name}.olean", path.name)
        audit_names.extend(re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",
                                      output, re.M))
    audit_file.write_text("".join(f"import {name}\n" for name in PARTS) +
                          "".join(f"#print axioms {name}\n" for name in dict.fromkeys(audit_names)),
                          encoding="utf-8")
    audit = run("lean", "-j2", audit_file.name)
    found = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                       audit, re.M)
    assert found and set(name for name, _ in found) == set(audit_names)
    assert all({item.strip() for item in ax.split(",") if item.strip()} <= AXIOMS for _, ax in found)
    log(f"Axiom audit PASS {len(found)}")

    original_checker = (bin_dir.parent / "src/lean/LeanChecker.lean").read_text(encoding="utf-8")
    driver = build / "ReplayTierA.lean"
    driver.write_text(original_checker[:original_checker.index("unsafe def replayFromFresh")] + """
unsafe def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for mod in modules do
    replayFromImports mod.toName
    IO.println s!"Kernel replay PASS {mod}"
""", encoding="utf-8")
    run("lean", "-j2", "--run", driver.name, *(e["module"] for e in entries if e["core"]), *PARTS)


if __name__ == "__main__":
    main()
