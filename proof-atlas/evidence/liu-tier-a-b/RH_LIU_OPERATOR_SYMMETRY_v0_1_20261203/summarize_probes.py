"""Verify exact Parseval, symmetry, and inequality invariants on evidence/operator_symmetry_probes.json."""

from fractions import Fraction
from pathlib import Path
import json


def mean_square_from_signal(sig: list) -> Fraction:
    total = Fraction(0)
    for x in sig:
        if isinstance(x, list):
            a, b = Fraction(x[0]), Fraction(x[1])
        else:
            a, b = Fraction(x), Fraction(0)
        total += a * a + b * b
    return total / len(sig)


def main() -> None:
    root = Path(__file__).resolve().parent
    data = json.loads((root / "evidence" / "operator_symmetry_probes.json").read_text(encoding="utf-8"))
    sigs = data["signals_input"]
    ms = {
        4: {
            "n4_shift1": mean_square_from_signal(sigs["n4_base"]),
            "n4_mirror": mean_square_from_signal(sigs["n4_base"]),
            "n4_unit3": mean_square_from_signal(sigs["n4_base"]),
            "n4_scale_cB": mean_square_from_signal(sigs["n4_base"]),
            "n4_dc_tilt1": mean_square_from_signal(sigs["n4_dc"]),
            "n4_lin_tilt_neg1": mean_square_from_signal(sigs["n4_lin"]),
        },
        12: mean_square_from_signal(sigs["n12"]),
        60: mean_square_from_signal(sigs["n60"]),
        720: mean_square_from_signal(sigs["n720"]),
        2310: mean_square_from_signal(sigs["n2310"]),
    }

    print("=== SIGNAL PROBES ===")
    for name, v in data["signal_probes"].items():
        op = v["operation"]
        n = v["period"]
        before = v["before"]
        after = v["after"]
        expected_before = ms[4][name] if n == 4 else ms[n]

        full_before = sum(Fraction(sec["full"]) for sec in before.values())
        full_after = sum(Fraction(sec["full"]) for sec in after.values())
        assert full_before == expected_before, (name, full_before, expected_before)
        for sec in before.values():
            assert Fraction(0) <= Fraction(sec["line"]) <= Fraction(sec["full"]), (name, sec)
        for sec in after.values():
            assert Fraction(0) <= Fraction(sec["line"]) <= Fraction(sec["full"]), (name, sec)

        if op in ("mirror", "unit"):
            assert before == after, f"{name}: {op} broke exact invariance!"
        elif op == "scale":
            c = Fraction(v["parameter"])
            c2 = c * c
            for q in before:
                assert Fraction(after[q]["full"]) == c2 * Fraction(before[q]["full"]), (name, q)
                assert Fraction(after[q]["line"]) == c2 * Fraction(before[q]["line"]), (name, q)
        elif op == "shift":
            for q in before:
                assert Fraction(after[q]["full"]) == Fraction(before[q]["full"]), (name, q)
            assert full_after == full_before, name

        max_line_diff = max(abs(Fraction(after[q]["line"]) - Fraction(before[q]["line"])) for q in before)
        print(
            f"{name}: N={n} op={op} param={v['parameter']} divisors={len(before)} "
            f"sum_full_before={full_before} sum_full_after={full_after} "
            f"exact_before_eq_after={before == after} max_line_diff={max_line_diff}"
        )

    print("=== WALK PROBES ===")
    for name, w in data["walk_probes"].items():
        assert w["before"]["line"] <= w["before"]["full"] + 1e-12, name
        assert w["after"]["line"] <= w["after"]["full"] + 1e-12, name
        print(
            f"{name}: N={w['base_shell']} eff={w['effective_shell']} q={w['conductor']} "
            f"steps={w['steps']} n6={w['n6']} tilt={w['tilt']} mode='{w['measurement']}' "
            f"before=(full={w['before']['full']:.6g}, line={w['before']['line']:.6g}) "
            f"after=(full={w['after']['full']:.6g}, line={w['after']['line']:.6g})"
        )


if __name__ == "__main__":
    main()
