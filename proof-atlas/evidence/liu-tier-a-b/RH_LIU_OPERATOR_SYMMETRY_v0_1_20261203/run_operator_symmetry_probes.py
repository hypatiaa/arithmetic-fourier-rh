"""Execute deterministic fvlt-fourier v0.8.0 operator_symmetry probe suites on nucleus."""

from fractions import Fraction
from math import gcd
from pathlib import Path
import datetime
import json
import subprocess

CLI = "/home/saphir/.local/bin/fvlt-fourier"


def call_tool(args: dict) -> dict:
    proc = subprocess.run(
        [CLI, "operator_symmetry", "--json", json.dumps(args)],
        check=True,
        capture_output=True,
        text=True,
    )
    return json.loads(proc.stdout)


def main() -> None:
    sig_12 = [[str(Fraction(t - 2, 3)), str(Fraction(3 - t * t, 5))] for t in range(1, 13)]
    sig_60 = [[1 if gcd(t, 60) == 1 else 0, (t % 5) - 2] for t in range(1, 61)]
    sig_720 = [1 if gcd(t, 720) == 1 else (t % 7) - 3 for t in range(1, 721)]
    sig_2310 = [1 if gcd(t, 2310) == 1 else (t % 5) - 2 for t in range(1, 2311)]

    signal_cases = [
        # N = 4 exact elementary controls
        ("n4_shift1", dict(mode="signal", signal=[2, 0, -2, 0], operation="shift", shift=1)),
        ("n4_mirror", dict(mode="signal", signal=[2, 0, -2, 0], operation="mirror")),
        ("n4_unit3", dict(mode="signal", signal=[2, 0, -2, 0], operation="unit", unit=3)),
        ("n4_scale_cB", dict(mode="signal", signal=[2, 0, -2, 0], operation="scale", scale="5/363")),
        ("n4_dc_tilt1", dict(mode="signal", signal=[2, 2, 2, 2], operation="tilt", tilt=1)),
        ("n4_lin_tilt_neg1", dict(mode="signal", signal=[2, 4, 6, 8], operation="tilt", tilt=-1)),
        # N = 12 complex Gaussian-rational signal across all 5 operations
        ("n12_mirror", dict(mode="signal", signal=sig_12, operation="mirror")),
        ("n12_scale", dict(mode="signal", signal=sig_12, operation="scale", scale="-3/2")),
        ("n12_unit5", dict(mode="signal", signal=sig_12, operation="unit", unit=5)),
        ("n12_shift2", dict(mode="signal", signal=sig_12, operation="shift", shift=2)),
        ("n12_tilt1", dict(mode="signal", signal=sig_12, operation="tilt", tilt=1)),
        # N = 60 and N = 720 factorial shells
        ("n60_mirror", dict(mode="signal", signal=sig_60, operation="mirror")),
        ("n60_unit7", dict(mode="signal", signal=sig_60, operation="unit", unit=7)),
        ("n60_shift1", dict(mode="signal", signal=sig_60, operation="shift", shift=1)),
        ("n60_scale_cB", dict(mode="signal", signal=sig_60, operation="scale", scale="5/363")),
        ("n720_mirror", dict(mode="signal", signal=sig_720, operation="mirror")),
        ("n720_unit7", dict(mode="signal", signal=sig_720, operation="unit", unit=7)),
        ("n720_unit13", dict(mode="signal", signal=sig_720, operation="unit", unit=13)),
        ("n720_shift1", dict(mode="signal", signal=sig_720, operation="shift", shift=1)),
        ("n720_tilt1", dict(mode="signal", signal=sig_720, operation="tilt", tilt=1)),
        # N = 2310 (2 * 3 * 5 * 7 * 11, squarefree core of Liu's 18480)
        ("n2310_mirror", dict(mode="signal", signal=sig_2310, operation="mirror")),
        ("n2310_scale_cB", dict(mode="signal", signal=sig_2310, operation="scale", scale="5/363")),
        ("n2310_unit13", dict(mode="signal", signal=sig_2310, operation="unit", unit=13)),
        ("n2310_unit17", dict(mode="signal", signal=sig_2310, operation="unit", unit=17)),
        ("n2310_shift1", dict(mode="signal", signal=sig_2310, operation="shift", shift=1)),
        ("n2310_tilt1", dict(mode="signal", signal=sig_2310, operation="tilt", tilt=1)),
    ]

    walk_cases = [
        ("walk_720_complete_pos", dict(mode="walk", N=720, steps=720, conductor=720, s=1.0, tilt=0.0, n6=1)),
        ("walk_720_complete_neg", dict(mode="walk", N=720, steps=720, conductor=720, s=1.0, tilt=0.0, n6=-1)),
        ("walk_720_win200_tilt0", dict(mode="walk", N=720, steps=200, conductor=720, s=1.0, tilt=0.0, n6=1)),
        ("walk_720_win200_tilt05", dict(mode="walk", N=720, steps=200, conductor=720, s=1.0, tilt=0.5, n6=1)),
        ("walk_720_win200_tilt_neg05", dict(mode="walk", N=720, steps=200, conductor=720, s=1.0, tilt=-0.5, n6=1)),
        ("walk_720_win200_tilt1", dict(mode="walk", N=720, steps=200, conductor=720, s=1.0, tilt=1.0, n6=-1)),
        ("walk_720_phi1_neg24_complete", dict(mode="walk", N=720, phi1=-24, steps=696)),
        ("walk_720_phi1_pos24_win200", dict(mode="walk", N=720, phi1=24, steps=200)),
        ("walk_720_phi3_352_complete", dict(mode="walk", N=720, phi3=352, steps=368)),
        ("walk_2310_q30_win210", dict(mode="walk", N=2310, conductor=30, steps=210, s=1.0, tilt=0.0, n6=1)),
        ("walk_2310_q210_complete_pos", dict(mode="walk", N=2310, conductor=210, steps=210, s=1.0, tilt=0.5, n6=1)),
        ("walk_2310_q210_complete_neg", dict(mode="walk", N=2310, conductor=210, steps=210, s=1.0, tilt=0.5, n6=-1)),
        ("walk_2310_q2310_win200_tilt05", dict(mode="walk", N=2310, conductor=2310, steps=200, s=1.0, tilt=0.5, n6=1)),
    ]

    signals_input = {
        "n4_base": [2, 0, -2, 0],
        "n4_dc": [2, 2, 2, 2],
        "n4_lin": [2, 4, 6, 8],
        "n12": sig_12,
        "n60": sig_60,
        "n720": sig_720,
        "n2310": sig_2310,
    }

    signal_results = {}
    for name, args in signal_cases:
        res = call_tool(args)
        # Store compact input key + full operator_symmetry output
        signal_results[name] = res

    walk_results = {name: call_tool(args) for name, args in walk_cases}

    out = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "tool": "fvlt-fourier v0.8.0 operator_symmetry",
        "standing": "Exact Gaussian-rational divisor energy and Walk Explorer finite measurements (empirical probes, not general theorems)",
        "signals_input": signals_input,
        "signal_probes": signal_results,
        "walk_probes": walk_results,
    }

    dest = Path(__file__).resolve().parent / "evidence" / "operator_symmetry_probes.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {dest} ({dest.stat().st_size} B), signal={len(signal_results)}, walk={len(walk_results)}")


if __name__ == "__main__":
    main()
