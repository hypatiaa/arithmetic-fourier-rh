"""Extract the original Perron proofs needed by CrystalBridgeConverseC4 for Lean 4.36."""
import argparse
import hashlib
from pathlib import Path
import re

VERIFIED = "297cc74563e151ea7bdf7732a6bd2da0898e6444b890e2a5754c30881084b536"
C4 = "0c8e91c07b7aa32b5bfb3a924e032e3ec83eaadb2ce5ad6206dfb642d56178b6"
FILES = ("VerticalIntegralShift", "PerronRampBounds", "PerronRampIntegral", "PerronRamp",
         "SmoothedPerronEuler", "SmoothedLSeriesEuler", "PerronGrowthTransfer")


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected source hash: {path}")
    return data.decode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verified", type=Path)
    parser.add_argument("original_c4", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = pinned(args.verified, VERIFIED)
    original_c4 = pinned(args.original_c4, C4)
    sections = dict(re.findall(r"/- BEGIN (\w+)\.lean -/(.*?)/- END \1\.lean -/", source, re.S))
    output = ["import Mathlib\n"]
    for name in FILES:
        section = sections[name]
        if name == "SmoothedPerronEuler":
            # The general L-series fragment uses only this projection from the
            # scalar zeta specialization. Preserve the proof body verbatim.
            start = section.index("theorem probe_re ")
            end = section.index("theorem zetaReciprocal_eq_moebius_series", start)
            section = "namespace RHConnections.PerronRamp\n" + section[start:end] + "end RHConnections.PerronRamp\n"
        output.append(f"/- From {name}.lean -/\n{section}")
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "PerronForC4.lean").write_text("\n".join(output), encoding="utf-8", newline="\n")
    assert original_c4.count("import Verified\n") == 1
    (args.output / "CrystalBridgeConverseC4.lean").write_text(
        original_c4.replace("import Verified\n", "import PerronForC4\n"),
        encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
