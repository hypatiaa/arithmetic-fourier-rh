"""Run exact Tier B local-model finite stress-test probes using fvlt-fourier v0.10.2 on nucleus."""
import json
import sys
from pathlib import Path

TOOLKIT = Path("/home/saphir/fvlt_fourier_mcp_v0_10_2_20261203")
if str(TOOLKIT) not in sys.path:
    sys.path.insert(0, str(TOOLKIT))

from dual_fock import dual_fock_crt
from garcia_torus import garcia_phase_torus
from gram_pairing import gram_pairing
from split_iwahori import split_cartan_report

OUT = Path(__file__).resolve().parent / "evidence" / "tier_b_probes.json"
OUT.parent.mkdir(parents=True, exist_ok=True)


def main() -> None:
    gram_probes = [
        {
            "name": "witt_self_probe_invisible",
            "args": {
                "gram": [[0, 1], [1, 0]],
                "marked": [[1], [0]],
                "transporter": [[2, 0], [0, "1/2"]],
                "probes": [[1], [0]],
            },
        },
        {
            "name": "witt_opposite_probe_detects_in_direction",
            "args": {
                "gram": [[0, 1], [1, 0]],
                "marked": [[1], [0]],
                "transporter": [[2, 0], [0, "1/2"]],
                "probes": [[0], [1]],
                "directions": [[1], [0]],
            },
        },
        {
            "name": "witt_full_basis_probes",
            "args": {
                "gram": [[0, 1], [1, 0]],
                "marked": [[1], [0]],
                "transporter": [[2, 0], [0, "1/2"]],
                "probes": [[1, 0], [0, 1]],
            },
        },
        {
            "name": "rank4_split_hermitian_partial_glued",
            "args": {
                "gram": [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
                "marked": [[1, 0], [0, 1], [0, 0], [0, 0]],
                "transporter": [[2, 0, 0, 0], [0, 3, 0, 0], [0, 0, "1/2", 0], [0, 0, 0, "1/3"]],
                "probes": [[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 0, 0]],
            },
        },
        {
            "name": "rank4_split_hermitian_full_glued",
            "args": {
                "gram": [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
                "marked": [[1, 0], [0, 1], [0, 0], [0, 0]],
                "transporter": [[2, 0, 0, 0], [0, 3, 0, 0], [0, 0, "1/2", 0], [0, 0, 0, "1/3"]],
                "probes": [[0, 0], [0, 0], [1, 0], [0, 1]],
                "directions": [[1, 0], [0, 1], [0, 0], [0, 0]],
            },
        },
        {
            "name": "complex_hermitian_unipotent_shear",
            "args": {
                "gram": [[0, [0, 1]], [[0, -1], 0]],
                "marked": [[0], [1]],
                "transporter": [[1, 1], [0, 1]],
                "probes": [[0], [1]],
                "directions": [[1], [0]],
            },
        },
        {
            "name": "degenerate_ambient_radical",
            "args": {
                "gram": [[1, 0], [0, 0]],
                "marked": [[0], [1]],
                "image": [[0], [3]],
                "probes": [[1, 0], [0, 1]],
            },
        },
    ]

    iwahori_probes = [
        {"name": "gl2_p2_exp2_0_d1", "args": {"p": 2, "exponents": [2, 0], "depth": 1}},
        {"name": "gl2_p3_exp4_0_d2", "args": {"p": 3, "exponents": [4, 0], "depth": 2}},
        {"name": "gl3_p5_exp3_1_0_d2", "args": {"p": 5, "exponents": [3, 1, 0], "depth": 2}},
        {"name": "gl3_p7_exp3_1_0_d1", "args": {"p": 7, "exponents": [3, 1, 0], "depth": 1}},
        {"name": "gl4_p11_exp4_2_0_0_d3", "args": {"p": 11, "exponents": [4, 2, 0, 0], "depth": 3}},
    ]

    torus_probes = [
        {"name": "torus_q7_g2_a1_b1", "args": {"q": 7, "generator": 2, "a": 1, "b": 1}},
        {"name": "torus_q7_g2_a1_b0_gaussian", "args": {"q": 7, "generator": 2, "a": 1, "b": 0}},
        {"name": "torus_q11_g3_a1_b1", "args": {"q": 11, "generator": 3, "a": 1, "b": 1}},
        {"name": "torus_q13_g2_a1_b1", "args": {"q": 13, "generator": 2, "a": 1, "b": 1}},
        {"name": "torus_q15_g2_a1_b1", "args": {"q": 15, "generator": 2, "a": 1, "b": 1}},
        {"name": "torus_q15_g4_a1_b1_fibre15", "args": {"q": 15, "generator": 4, "a": 1, "b": 1}},
        {"name": "torus_q17_g3_a1_b1", "args": {"q": 17, "generator": 3, "a": 1, "b": 1}},
        {"name": "torus_q19_g2_a1_b1", "args": {"q": 19, "generator": 2, "a": 1, "b": 1}},
        {"name": "torus_q23_g5_a1_b1", "args": {"q": 23, "generator": 5, "a": 1, "b": 1}},
        {"name": "torus_q29_g2_a1_b1", "args": {"q": 29, "generator": 2, "a": 1, "b": 1}},
        {"name": "torus_q31_g3_a1_b1", "args": {"q": 31, "generator": 3, "a": 1, "b": 1}},
        {"name": "torus_q35_g6_a1_b1_fibre35", "args": {"q": 35, "generator": 6, "a": 1, "b": 1}},
        {"name": "torus_q35_g2_a1_b1", "args": {"q": 35, "generator": 2, "a": 1, "b": 1}},
        {"name": "torus_q61_g2_a1_b1", "args": {"q": 61, "generator": 2, "a": 1, "b": 1}},
    ]

    dual_fock_probes = [
        {
            "name": "crt_7_11",
            "args": {"n1": 7, "n2": 11, "modes1": [[0, 1, 0], [1, "1/2", 0]], "modes2": [[1, 1, 0], [2, 0, "1/2"]], "mode_limit": 16},
        },
        {
            "name": "crt_15_16",
            "args": {"n1": 15, "n2": 16, "modes1": [[1, 1, 0], [2, 0, 1]], "modes2": [[1, "1/2", "1/2"], [3, 1, 0]], "mode_limit": 16},
        },
        {
            "name": "crt_30_1001_spine",
            "args": {"n1": 30, "n2": 1001, "modes1": [[0, 1, 0], [1, 1, 0]], "modes2": [[1, 1, 0], [2, 0, 1]], "mode_limit": 16},
        },
        {
            "name": "crt_720_1001_shell",
            "args": {"n1": 720, "n2": 1001, "modes1": [[1, 1, 0], [7, 0, 1]], "modes2": [[1, "1/2", 0], [3, 0, "1/2"]], "mode_limit": 16},
        },
    ]

    results = {
        "toolkit": str(TOOLKIT),
        "gram_pairing": [{"name": p["name"], "args": p["args"], "result": gram_pairing(**p["args"])} for p in gram_probes],
        "split_iwahori": [{"name": p["name"], "args": p["args"], "result": split_cartan_report(**p["args"])} for p in iwahori_probes],
        "garcia_torus": [{"name": p["name"], "args": p["args"], "result": garcia_phase_torus(**p["args"])} for p in torus_probes],
        "dual_fock": [{"name": p["name"], "args": p["args"], "result": dual_fock_crt(**p["args"])} for p in dual_fock_probes],
    }
    OUT.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT} with {sum(len(results[k]) for k in ('gram_pairing','split_iwahori','garcia_torus','dual_fock'))} probes")


if __name__ == "__main__":
    main()
