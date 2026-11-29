"""Check this atlas release against the original Lean sources and exported kernel edges."""
import argparse
import hashlib
import json
from pathlib import Path
from urllib.parse import quote
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
PIN = "a6ac91a412dcbaab31801355ec5707024a71bf65"
RAW = f"https://raw.githubusercontent.com/TomasOrtega/RH/{PIN}/extracted/lean/src/"


def load(name):
    return json.loads((HERE / name).read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edges", type=Path, help="Original project_edges.tsv (user TAB dependency)")
    parser.add_argument("--sources", type=Path, help="Pinned extracted/lean/src directory, otherwise fetch from GitHub")
    args = parser.parse_args()
    weil, slope, deligne = (load(f) for f in ("weil_walk.json", "slope_walk.json", "deligne_paths.json"))
    assert weil["revision"] == slope["revision"] == PIN
    edges = set(map(tuple, weil["edges"]))
    edges.update((e["consumer"], e["dependency"]) for e in slope["edges"])
    for steps in deligne["routes"].values():
        edges.update(zip(steps[1:], steps))
    if args.edges:
        missing = {f"{a}\t{b}\n" for a, b in edges}
        with args.edges.open(encoding="utf-8") as stream:
            for line in stream:
                missing.discard(line)
                if not missing:
                    break
        assert not missing, sorted(missing)
    records = [(name, v["file"], v["line"], v["snippet"].splitlines()[0], v["sha256"])
               for name, v in weil["nodes"].items()]
    records += [(name, v["file"], v["line"], v["code"].splitlines()[0], slope["files"][v["file"]])
                for name, v in slope["declarations"].items()]
    records += [(name, v["file"], v["line_kw"], v["declaration_line"], None)
                for name, v in deligne["declarations"].items()]
    from concurrent.futures import ThreadPoolExecutor
    def read(file):
        data = ((args.sources/file).read_bytes() if args.sources else
                urlopen(RAW + quote(file), timeout=40).read())
        return file, data
    with ThreadPoolExecutor(max_workers=5) as pool:
        sources = dict(pool.map(read, sorted({r[1] for r in records})))
    for name, file, line, text, digest in records:
        data = sources[file]
        if digest:
            assert hashlib.sha256(data).hexdigest() == digest, file
        assert data.decode("utf-8-sig").splitlines()[line-1].strip() == text.strip(), (name, line)
    print(f"Verified {len({r[0] for r in records})} declarations in {len(sources)} pinned source files.")
    print(f"{len(edges)} distinct directed edges" + (" verified." if args.edges else " recorded. Supply --edges for graph replay."))


if __name__ == "__main__":
    main()
