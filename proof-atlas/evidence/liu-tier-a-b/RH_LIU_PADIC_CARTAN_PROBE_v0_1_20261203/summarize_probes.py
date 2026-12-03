"""Print exact summary tables and verify invariants across evidence/padic_cartan_probes.json."""

from fractions import Fraction
from pathlib import Path
import json


def main() -> None:
    root = Path(__file__).resolve().parent
    data = json.loads((root / "evidence" / "padic_cartan_probes.json").read_text(encoding="utf-8"))
    print("=== UNITARY PROBES ===")
    for name, v in data["unitary_probes"].items():
        c = v["cartan"]
        assert v["flag_index"] * v["iwahori_order"] == v["group_order"], name
        assert v["full_conjugacy_orbit_size"] * v["centralizer_order"] == v["group_order"], name
        assert sum(cs["hits"] for cs in v["flag_cosets"]) == v["orbital"]["full"]["hits"], name
        print(
            f"{name}: p={v['p']} k={v['k']} D={v['discriminant']} split={v['splitting']} "
            f"G={v['group_order']} I={v['iwahori_order']} U={v['pro_unipotent_order']} "
            f"idx={v['flag_index']} C={v['centralizer_order']} orb={v['orbital']['full']['probability']} "
            f"shift={c['valuation_shift']} val={c['valuation_before']}->{c['valuation_after']} "
            f"out_prec={c['output_absolute_precision']} pos={c['has_positive_output_precision']}"
        )

    print("=== SPLIT_GL PROBES ===")
    for name, v in data["split_gl_probes"].items():
        v_iw = Fraction(v["volumes"]["iwahori"])
        v_cap = Fraction(v["volumes"]["iwahori_intersect_cartan_conjugate"])
        v_dbl = Fraction(v["volumes"]["iwahori_cartan_double_coset"])
        cosets = v["iwahori_double_coset_right_cosets"]
        assert cosets == v["p"] ** v["translation_length"], name
        assert v_cap * v_dbl == v_iw ** 2, name
        assert v_dbl / v_iw == cosets, name
        min_pos_thresh = min(
            rs["intersection_min_valuation"] for rs in v["root_spaces"] if rs["a"] < rs["b"] and rs["valuation_shift"] > 0
        )
        assert min_pos_thresh >= 1, name
        print(
            f"{name}: p={v['p']} r={v['rank']} exp={v['exponents']} len={v['translation_length']} "
            f"I={v['volumes']['iwahori']} cap={v['volumes']['iwahori_intersect_cartan_conjugate']} "
            f"dbl={v['volumes']['iwahori_cartan_double_coset']} cosets={cosets} min_strict_thresh={min_pos_thresh}"
        )


if __name__ == "__main__":
    main()
