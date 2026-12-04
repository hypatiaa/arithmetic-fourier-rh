"""Execute deterministic fvlt-fourier v0.7.0 padic_cartan_coset_probe suites on nucleus."""

from pathlib import Path
import datetime
import json
import subprocess

CLI = "/home/saphir/.local/bin/fvlt-fourier"


def call_probe(args: dict) -> dict:
    proc = subprocess.run(
        [CLI, "padic_cartan_coset_probe", "--json", json.dumps(args)],
        check=True,
        capture_output=True,
        text=True,
    )
    return json.loads(proc.stdout)


def main() -> None:
    unitary_cases = [
        # Suite 1A: Liu D = -9239 across all 5 primes dividing 18480
        ("liu_9239_p2_k1", dict(p=2, k=1, discriminant=-9239)),
        ("liu_9239_p2_k2", dict(p=2, k=2, discriminant=-9239)),
        ("liu_9239_p2_k3", dict(p=2, k=3, discriminant=-9239)),
        ("liu_9239_p3_k1", dict(p=3, k=1, discriminant=-9239)),
        ("liu_9239_p3_k2", dict(p=3, k=2, discriminant=-9239)),
        ("liu_9239_p5_k1", dict(p=5, k=1, discriminant=-9239)),
        ("liu_9239_p7_k1", dict(p=7, k=1, discriminant=-9239)),
        ("liu_9239_p11_k1", dict(p=11, k=1, discriminant=-9239)),
        # Shear and central tests at p = 3, 5, 11 for D = -9239
        (
            "liu_9239_p3_shear_pro_unipotent",
            dict(p=3, k=1, discriminant=-9239, operator=[[1, [0, 1]], [0, 1]], test_kind="pro_unipotent"),
        ),
        (
            "liu_9239_p5_shear_pro_unipotent",
            dict(p=5, k=1, discriminant=-9239, operator=[[1, [0, 1]], [0, 1]], test_kind="pro_unipotent"),
        ),
        (
            "liu_9239_p11_central_iwahori",
            dict(p=11, k=1, discriminant=-9239, operator=[[-1, 0], [0, -1]], test_kind="iwahori"),
        ),
        (
            "liu_9239_p11_central_pro_unipotent",
            dict(p=11, k=1, discriminant=-9239, operator=[[-1, 0], [0, -1]], test_kind="pro_unipotent"),
        ),
        # Split-component asymmetry (component 0 vs 1) with Cartan shift
        (
            "liu_9239_p5_comp0_cartan",
            dict(
                p=5,
                discriminant=-9239,
                operator=[[2, [2, 1]], [0, 2]],
                target=[[2, 0], [0, 2]],
                split_component=0,
                exponents=[1, 0],
                root=[1, 0],
                coefficient=[2, 1],
            ),
        ),
        (
            "liu_9239_p5_comp1_cartan",
            dict(
                p=5,
                discriminant=-9239,
                operator=[[2, [2, 1]], [0, 2]],
                target=[[2, 0], [0, 2]],
                split_component=1,
                exponents=[1, 0],
                root=[1, 0],
                coefficient=[2, 1],
            ),
        ),
        (
            "liu_9239_p2_k2_comp0_cartan",
            dict(
                p=2,
                k=2,
                discriminant=-9239,
                split_component=0,
                exponents=[2, 0],
                root=[1, 0],
                coefficient=[1, 1],
            ),
        ),
        (
            "liu_9239_p2_k2_comp1_cartan",
            dict(
                p=2,
                k=2,
                discriminant=-9239,
                split_component=1,
                exponents=[2, 0],
                root=[1, 0],
                coefficient=[1, 1],
            ),
        ),
        # Suite 1B: Dyadic p=2 and odd p=3 ramified/inert/split contrasts
        ("dyadic_d4_ramified_k1_fd1", dict(p=2, k=1, discriminant=-4, flag_depth=1, exponents=[1, 0], root=[1, 0])),
        ("dyadic_d4_ramified_k1_fd2", dict(p=2, k=1, discriminant=-4, flag_depth=2, exponents=[1, 0], root=[1, 0])),
        ("dyadic_d4_ramified_k2_fd1", dict(p=2, k=2, discriminant=-4, flag_depth=1, exponents=[1, 0], root=[1, 0])),
        ("dyadic_d4_ramified_k2_fd2", dict(p=2, k=2, discriminant=-4, flag_depth=2, exponents=[1, 0], root=[1, 0])),
        (
            "dyadic_d4_naive_lift_mod2",
            dict(p=2, k=2, discriminant=-4, operator=[[1, 0], [0, [1, 2]]], target=[[1, 0], [0, 1]], test_depth=1),
        ),
        ("dyadic_d8_ramified_k1", dict(p=2, k=1, discriminant=-8)),
        ("dyadic_d8_ramified_k2", dict(p=2, k=2, discriminant=-8)),
        ("dyadic_d3_inert_k1", dict(p=2, k=1, discriminant=-3)),
        ("dyadic_d3_inert_k2", dict(p=2, k=2, discriminant=-3)),
        ("dyadic_d7_split_k1", dict(p=2, k=1, discriminant=-7)),
        ("dyadic_d7_split_k2", dict(p=2, k=2, discriminant=-7)),
        (
            "p3_d3_ramified_k1_fd2_cartan",
            dict(p=3, k=1, discriminant=-3, flag_depth=2, exponents=[2, 0], root=[1, 0], coefficient=[0, "1/3"]),
        ),
        ("p3_d4_inert_k1_cartan", dict(p=3, k=1, discriminant=-4, exponents=[3, -1], root=[1, 0], coefficient="1/3")),
        ("p3_d4_inert_k2", dict(p=3, k=2, discriminant=-4)),
    ]

    split_gl_cases = []
    for p in [2, 3, 5, 7, 11, 9239]:
        split_gl_cases.extend([
            (f"split_gl_r2_p{p}", dict(mode="split_gl", p=p, exponents=[2, 0], depth=3)),
            (f"split_gl_r3_p{p}", dict(mode="split_gl", p=p, exponents=[2, 1, 0], depth=3)),
            (f"split_gl_r5_strict_p{p}", dict(mode="split_gl", p=p, exponents=[3, 2, 1, 0, -1], depth=2)),
            (f"split_gl_r5_cut_p{p}", dict(mode="split_gl", p=p, exponents=[2, 2, 0, 0, 0], depth=3)),
            (f"split_gl_r7_cut_p{p}", dict(mode="split_gl", p=p, exponents=[1, 1, 1, 0, 0, 0, 0], depth=2)),
        ])

    out = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "tool": "fvlt-fourier v0.7.0 padic_cartan_coset_probe",
        "standing": "Exact finite counting and rational Cartan arithmetic (empirical diagnostic probes, not general theorems)",
        "unitary_probes": {name: call_probe(args) for name, args in unitary_cases},
        "split_gl_probes": {name: call_probe(args) for name, args in split_gl_cases},
    }

    dest = Path(__file__).resolve().parent / "evidence" / "padic_cartan_probes.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {dest} ({dest.stat().st_size} B), unitary={len(out['unitary_probes'])}, split_gl={len(out['split_gl_probes'])}")


if __name__ == "__main__":
    main()
