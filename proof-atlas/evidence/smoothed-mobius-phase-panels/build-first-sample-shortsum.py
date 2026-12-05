"""Generate and replay paired short-sum shards with Lean's kernel on Scout."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import os
from pathlib import Path
import re
import subprocess


BASE = "FirstSampleShortSumBatch"
FINALIZER = "FirstSampleShortSumFinalize"
N = 691_008


@dataclass(frozen=True)
class Block:
    lo: int
    hi: int

    @property
    def module(self):
        return f"ShortSum{self.lo:06d}To{self.hi:06d}"

    @property
    def certificate(self):
        return f"paired{self.lo}To{self.hi}"


def record_progress(out, block_size):
    leaves = []
    joins = 0
    for path in out.glob("ShortSum*To*.olean"):
        match = re.fullmatch(r"ShortSum(\d+)To(\d+)\.olean", path.name)
        if match is None:
            continue
        lo, hi = map(int, match.groups())
        if (lo - 1) % block_size == 0 and hi == min(lo + block_size, N + 1):
            leaves.append(Block(lo, hi))
        else:
            joins += 1
    covered = sum(block.hi - block.lo for block in leaves)
    total = (N + block_size - 1) // block_size
    final = (out / f"Audit{Block(1, N + 1).module}.olean").is_file()
    now = datetime.now(timezone.utc).isoformat(timespec="seconds")
    line = (f"{now}  leaves={len(leaves)}/{total}  paired_terms={covered}/{N}  "
            f"joins={joins}/{total - 1}  final_audit={'complete' if final else 'pending'}")
    with (out / "paired-progress.log").open("a", encoding="utf-8") as log:
        print(line, file=log)
    print(line)


def declarations(imports):
    return ["module", "", f"public import {BASE}", f"meta import {BASE}",
            *(f"import {module}" for module in imports if module != BASE), "",
            "open FVLT.PhaseAwarePanels.FirstSampleShortSum",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 8192", ""]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--imports", type=Path, required=True,
                        help="Directory with the previously built first-sample Lean imports")
    parser.add_argument("--mathlib-root", type=Path, required=True,
                        help="Lake project holding the pinned Mathlib dependency builds")
    parser.add_argument("--out", type=Path, required=True,
                        help="Separate directory containing a copy of the base .lean source")
    parser.add_argument("--lo", type=int, default=1)
    parser.add_argument("--hi", type=int, default=N + 1, help="Exclusive endpoint")
    parser.add_argument("--block-size", type=int, default=512)
    parser.add_argument("--precision", type=int, default=10**22)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--finalize-only", action="store_true",
                        help="Check the finished full-width merge without starting leaf or merge jobs")
    parser.add_argument("--status", action="store_true",
                        help="Append counts of committed leaves and joins without running Lean")
    args = parser.parse_args()
    if not 1 <= args.lo < args.hi <= N + 1:
        parser.error("require 1 ≤ lo < hi ≤ 691009")
    if min(args.jobs, args.precision, args.block_size) < 1:
        parser.error("jobs, precision, and block size must be positive")
    if args.finalize_only and (args.lo, args.hi) != (1, N + 1):
        parser.error("--finalize-only requires the complete interval")

    out = args.out.resolve()
    if args.status:
        record_progress(out, args.block_size)
        return
    base_source = (out / f"{BASE}.lean").read_bytes()
    identity = f"{hashlib.sha256(base_source).hexdigest()} {args.precision} {args.block_size}\n"
    manifest = out / "paired-block-build.txt"
    if manifest.exists() and manifest.read_text() != identity:
        parser.error("base source, precision, or block size changed; use a fresh output directory")
    manifest.write_text(identity)
    packages = args.mathlib_root.resolve() / ".lake" / "packages"
    libraries = sorted(p / ".lake" / "build" / "lib" / "lean" for p in packages.iterdir())
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, args.imports.resolve(),
                                               *(p for p in libraries if p.is_dir())]))
    lean = args.lean.resolve()

    def compile_module(module, lines=None):
        source = out / f"{module}.lean"
        artifact = out / f"{module}.olean"
        if lines is not None:
            body = "\n".join([*lines, ""])
            dependencies = [out / f"{line.split()[-1]}.olean"
                            for line in lines if line.startswith(("import ", "public import ", "meta import "))]
            if source.exists() and source.read_text() == body:
                if artifact.exists() and artifact.stat().st_mtime_ns >= max(
                    path.stat().st_mtime_ns for path in [source, *dependencies]
                ):
                    return
            else:
                source.write_text(body)
        elif artifact.exists() and artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns:
            return
        print(f"Building {module}", flush=True)
        pending = artifact.with_suffix(".pending.olean")
        subprocess.run([str(lean), "-j1", "-o", pending.name, source.name],
                       cwd=out, env=env, check=True)
        for suffix in (".private", ".server"):
            sidecar = Path(str(pending) + suffix)
            if sidecar.exists():
                sidecar.replace(Path(str(artifact) + suffix))
        pending.replace(artifact)

    def compile_leaf(block):
        compile_module(block.module, [*declarations([BASE]),
                       f"paired_short_sum_theorem {block.certificate} := pairedShortSumNear% "
                       f"{block.lo} {block.hi} {args.precision}"])

    def compile_join(pair):
        left, right = pair
        if left.hi != right.lo:
            raise ValueError("paired short-sum blocks must be adjacent")
        block = Block(left.lo, right.hi)
        compile_module(block.module, [*declarations([left.module, right.module]),
                       f"paired_short_sum_theorem {block.certificate} := joinPairedShortSumNear% "
                       f"{left.lo} {left.hi} {right.hi} {left.certificate} {right.certificate}"])
        return block

    compile_module(BASE)
    if not args.finalize_only:
        blocks = [Block(lo, min(lo + args.block_size, args.hi))
                  for lo in range(args.lo, args.hi, args.block_size)]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(compile_leaf, blocks))
            while len(blocks) > 1:
                pairs = zip(blocks[::2], blocks[1::2])
                remainder = blocks[-1:] if len(blocks) % 2 else []
                blocks = list(pool.map(compile_join, pairs)) + remainder

    block = Block(args.lo, args.hi)
    if not (out / f"{block.module}.olean").is_file():
        parser.error(f"missing committed merged certificate {block.module}")
    full = (block.lo, block.hi) == (1, N + 1)
    audit = [*declarations([block.module])]
    if full:
        compile_module(FINALIZER)
        audit[3:3] = [f"import {FINALIZER}", f"meta import {FINALIZER}"]
        audit += ["public theorem firstSamplePairedShortSumDisks : directDisk ∧ reflectedDisk :=",
                  f"  certifiedPairedShortSumDisks% {block.certificate}",
                  "#print axioms firstSamplePairedShortSumDisks"]
    else:
        audit += [f"#print axioms {block.certificate}"]
    compile_module(f"Audit{block.module}", audit)


if __name__ == "__main__":
    main()
