"""Recompile local first-sample sources in module mode in a separate Scout staging tree."""

import argparse
import os
from pathlib import Path
import re
import subprocess


LOCAL_IMPORT = re.compile(r"^import (\w+(?:\.\w+)*)\s*$", re.MULTILINE)
MODIFIERS = re.compile(r"^(?:(?:private|public|meta)\s+)*import (\w+(?:\.\w+)*)\s*$", re.MULTILINE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--mathlib-root", type=Path, required=True)
    parser.add_argument("--sources", type=Path, action="append", required=True,
                        help="Search local .lean sources here before using an existing .olean")
    parser.add_argument("--imports", type=Path, action="append", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--allow", action="append", default=[],
                        help="Keep this already modular input external even if source exists")
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()

    out = args.out.resolve()
    source_dirs = [path.resolve() for path in args.sources]
    imported_dirs = [path.resolve() for path in args.imports]
    if any(out == path or out.is_relative_to(path) for path in [*source_dirs, *imported_dirs]):
        parser.error("staging output must be separate from all source and import directories")
    out.mkdir(parents=True, exist_ok=True)
    packages = args.mathlib_root.resolve() / ".lake" / "packages"
    libraries = sorted(p / ".lake" / "build" / "lib" / "lean" for p in packages.iterdir())
    libraries = [path for path in libraries if path.is_dir()]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *imported_dirs, *libraries]))
    lean = args.lean.resolve()
    done = set()

    def compile_module(module):
        if module in done:
            return
        path = Path(*module.split("."))
        artifact = path.with_suffix(".olean")
        original = next((directory / path.with_suffix(".lean") for directory in source_dirs
                         if (directory / path.with_suffix(".lean")).is_file()), None)
        if module in args.allow or original is None:
            if not any((directory / artifact).is_file() for directory in [*imported_dirs, *libraries]):
                raise FileNotFoundError(f"unavailable import {module}")
            done.add(module)
            return

        contents = original.read_text(encoding="utf-8-sig")
        if contents.lstrip().startswith("module\n"):
            inputs = MODIFIERS.findall(contents)
        else:
            inputs = LOCAL_IMPORT.findall(contents)
            if not inputs:
                raise ValueError(f"expected a local import header in {original}")
            header = ["module", "", *(f"public import {name}" for name in inputs)]
            header += [f"public meta import {name}" for name in inputs
                       if name.startswith(("FirstSample", "Enclosure"))]
            contents = "\n".join([*header, "", "set_option backward.privateInPublic true",
                                  "@[expose] public section", "",
                                  LOCAL_IMPORT.sub("", contents).lstrip()])

        for name in dict.fromkeys(inputs):
            compile_module(name)
        staged = out / path.with_suffix(".lean")
        output = out / artifact
        staged.parent.mkdir(parents=True, exist_ok=True)
        if not staged.exists() or staged.read_text(encoding="utf-8") != contents:
            staged.write_text(contents, encoding="utf-8")
        dependencies = [out / Path(*name.split(".")).with_suffix(".olean") for name in inputs]
        newest = max(p.stat().st_mtime_ns for p in [staged, *(p for p in dependencies if p.exists())])
        if not output.exists() or output.stat().st_mtime_ns < newest:
            print(f"Building modular copy of {module}", flush=True)
            subprocess.run([str(lean), "-j1", "-o", str(artifact), str(staged.relative_to(out))],
                           cwd=out, env=env, check=True)
        done.add(module)

    for module in args.modules:
        compile_module(module)


if __name__ == "__main__":
    main()
