"""Inspect the pinned ERH and Dedekind Lean sources, including the vendored class field theory.

Pass the two GitHub source tarballs as positional arguments. This checks source imports
and visible tokens, independently of Lean, and cannot certify the kernel axiom report.
"""
import argparse
from collections import Counter
import re
import tarfile


PINS = {
    "erh-totally-real": "c578e9b1b80b7d649bde82eb8f0ff02d176ae301",
    "DedekindZetaZeroFree": "15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4",
}
OUTER_TOKEN = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
COMMENT_DELIMITER = re.compile(r"/-|-/" )
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)")
FLAG = re.compile(r"\b(axiom|admit|sorry|sorryAx|native_decide)\b")


def code_only(source):
    """Mask strings, line comments, and Lean's nested block comments."""
    chunks = []
    pos = level = 0
    while pos < len(source):
        match = (COMMENT_DELIMITER if level else OUTER_TOKEN).search(source, pos)
        end = match.start() if match else len(source)
        chunks.append("\n" * source.count("\n", pos, end) + " " if level else source[pos:end])
        if not match:
            break
        token = match.group()
        if token == "/-":
            level += 1
        elif level and token == "-/":
            level -= 1
        chunks.append("\n" * token.count("\n") + " ")
        pos = match.end()
    return "".join(chunks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", nargs=2)
    args = parser.parse_args()
    modules = {}
    for file in args.archives:
        with tarfile.open(file) as archive:
            archive_root = archive.next().name
            repo = next(repo for repo, pin in PINS.items() if archive_root == repo + "-" + pin)
            for member in archive:
                path = member.name.removeprefix(archive_root + "/")
                if not member.isfile() or not path.endswith(".lean"):
                    continue
                name = path.removeprefix("lean/").removeprefix("vendor/class-field-theory/Lean4/")
                module = name[:-5].replace("/", ".")
                if module in modules:
                    # Lake files are not imported theorem modules.
                    assert module == "lakefile", module
                    continue
                code = code_only(archive.extractfile(member).read().decode("utf-8-sig"))
                findings = [(m.group(), code.count("\n", 0, m.start()) + 1) for m in FLAG.finditer(code)]
                modules[module] = repo, path, set(IMPORT.findall(code)), findings
    for root in ("New.Reduction.OneSidedBound", "main"):
        reached = set()
        external = set()
        queue = [root]
        while queue:
            module = queue.pop()
            if module in reached:
                continue
            reached.add(module)
            for child in modules[module][2]:
                if child in modules:
                    queue.append(child)
                else:
                    external.add(child)
        print(root, "source files", dict(Counter(modules[m][0] for m in reached)))
        print("external module namespaces", dict(Counter(m.partition(".")[0] for m in external)))
        print("imports external.lean:", "external" in reached)
        print("source tokens:", sorted((m, modules[m][3]) for m in reached if modules[m][3]))


if __name__ == "__main__":
    main()
