"""Execute fvlt-fourier v0.9.0 scale_budget_probe verification and adversarial boundary suite on nucleus."""

from pathlib import Path
import datetime
import json
import subprocess

CLI = "/home/saphir/.local/bin/fvlt-fourier"


def call_probe(args: dict) -> dict:
    proc = subprocess.run(
        [CLI, "scale_budget_probe", "--json", json.dumps(args)],
        check=True,
        capture_output=True,
        text=True,
    )
    return json.loads(proc.stdout)


def base_scalar_params() -> dict:
    return dict(
        y="1e500", X0="1e500", eps="99/10000", beta="3/4", H0=1,
        b_p="1e50000", x1=100, m="1e250", u=1, v=1, f=3840,
        q0=18480, d0=9239, d=9239, N=11, p=3, AP_exponent=3000, C_remainder=1,
        D=1, n_d=1, d_X=1, dimS=1, dimF=1, dimU=1, preimage_dim=1, card_t=1,
        projected_hs_sq=1, mean_mixed_hs_sq=1, compressed_energy=1,
        prime_charge=0, clearing_det_val=0, sum_charge_logp=0, e_p=0, g_p=0,
        local_det_val=0, tuple_det_val=0, local_gauge=1, sum_elogp=0, sum_glogp=0,
        sum_floorlogp=0, sum_logp=0, c_B=1, unscaled_norm_sq=1, marked_norm_sq=1,
        marked_index=0, gram_det=1, short_norm_sq=1, gamma_abs=1,
        cleared_gauge_kappa=1, cleared_gauge_conjugate_kappa=1,
        A=0, c=0, delta=0, j_gamma=0, j_Z=0,
        R=0, R_q0_floor_y=0, R_q0_x=0, R_q0_x1=0, R_q0_y=0, R_1_x1=0, S_q0_x=0,
    )


def nonzero_D1e12_params() -> dict:
    p = base_scalar_params()
    p.update(
        D="1e12",
        n_d="1e12",
        d_X="1e6",
        dimS="1e6",
        dimF="1e12",
        x1="1e10000",
        A="1e50523",
        c="1e50535",
        delta="1e50536",
        marked_index="1e50520",
        j_gamma=1,
        j_Z=1,
        R="1e100",
        R_q0_floor_y="1e-50400",
        R_q0_x="1e-50400",
        R_q0_y="1e-50400",
        C_remainder="1e-50000",
    )
    return p


def huge_D1e100000_params() -> dict:
    p = base_scalar_params()
    p.update(
        D="1e100000",
        n_d="1e100000",
        d_X="1e50000",
        dimS="1e50000",
        dimF="1e100000",
        x1="1e10000",
        A="1e50523",
        c="1e50535",
        delta="1e150520",
        marked_index="1e50520",
        j_gamma=1,
        j_Z=1,
        R="1e100",
        R_q0_floor_y="1e-50400",
        R_q0_x="1e-50400",
        R_q0_y="1e-50400",
        C_remainder="1e-50000",
    )
    return p


def main() -> None:
    derive = ["B", "a", "E0", "L", "I0", "x", "b_short", "s", "phi"]
    cases = []

    # 1. Baseline & nontrivial nonzero-remainder full 12-block runs
    cases.append(("baseline_full_12blocks", dict(parameters=base_scalar_params(), derive=derive)))
    cases.append(("nonzero_R_D1e12_full_12blocks", dict(parameters=nonzero_D1e12_params(), derive=derive)))
    cases.append(("huge_D1e100000_full_12blocks", dict(parameters=huge_D1e100000_params(), derive=derive)))

    # 2. Tight zero-free strip beta = 51/100, eps = 1/1250:
    # strip.absorption clears at X0 = 1e1100; coupled.log_floor fails at y = 1e1100;
    # arch_margin vs hB_le pinches b_p at y = 1e2500; and y = 1e8000, b_p = 1e795000 certifies all.
    cases.append((
        "tight_strip_X0_fails_log_floor",
        dict(
            parameters=dict(beta="51/100", eps="1/1250", H0=1, phi=3840, X0="1e1100", y="1e1100"),
            constraints=["strip.exponent_gap", "strip.absorption", "strip.eventual_domain", "coupled.log_floor"],
            precision=80,
        ),
    ))
    cases.append((
        "tight_strip_beta52_y1e1200_pinched",
        dict(
            parameters=dict(
                beta="52/100", eps="1/400", H0=1, phi=3840, X0="1e1200", y="1e1200",
                b_p="1e118000", x1="1e50", u=1, v=1, f=3840, A=0, m="1e600", R=0, D=1, n_d=1, s=0,
            ),
            constraints=[
                "strip.exponent_gap", "strip.absorption", "strip.eventual_domain",
                "coupled.log_floor", "p47_1.aux_scale", "pillar1.hx1_pow4",
                "p7_10.arch_margin", "pillar3.hB_le", "pillar3.hm_le",
            ],
            derive=["B", "a", "E0", "L", "x"],
            precision=80,
        ),
    ))
    cases.append((
        "tight_strip_beta52_y1e2500_all_hold",
        dict(
            parameters=dict(
                beta="52/100", eps="1/400", H0=1, phi=3840, X0="1e1200", y="1e2500",
                b_p="1e245000", x1="1e100", u=1, v=1, f=3840, A=0, m="1e1250", R=0, D=1, n_d=1, s=0,
            ),
            constraints=[
                "strip.exponent_gap", "strip.absorption", "strip.eventual_domain",
                "coupled.log_floor", "p47_1.aux_scale", "pillar1.hx1_pow4",
                "p7_10.arch_margin", "pillar3.hB_le", "pillar3.hm_le",
            ],
            derive=["B", "a", "E0", "L", "x"],
            precision=80,
        ),
    ))

    # 3. Exact b_p window boundary pinches at y = 1e500, eps = 99/10000
    for k in (48976, 48977, 77413, 77414):
        p = base_scalar_params()
        p["b_p"] = f"1e{k}"
        cases.append((
            f"bp_boundary_1e{k}",
            dict(parameters=p, constraints=["p7_10.arch_margin", "pillar3.hB_le"], derive=derive),
        ))

    # 4. Exact x1 window boundary pinches at y = 1e500, eps = 99/10000, b_p = 1e50000:
    # (1e500)^(99/120000) = 10^0.4125 ~ 2.585, so log(13) ~ 2.565 fails while log(14) ~ 2.639 holds.
    for x1_label, x1_val in [("13", 13), ("14", 14), ("1e12500", "1e12500"), ("1e12501", "1e12501")]:
        p = base_scalar_params()
        p["x1"] = x1_val
        cases.append((
            f"x1_boundary_{x1_label}",
            dict(parameters=p, constraints=["p47_1.aux_scale", "pillar1.hx1_pow4"], derive=derive),
        ))

    # 5. Coupled log-floor elimination boundary at eps = 1/200
    bound = 2**1200
    for label, y_val in [("2pow1200_minus_1", str(bound - 1)), ("2pow1200_exact", str(bound)), ("2pow1200_box", [str(bound - 1), str(bound)])]:
        cases.append((
            f"log_floor_{label}",
            dict(parameters=dict(y=y_val, eps="1/200"), constraints=["coupled.log_floor"], precision=120),
        ))

    # 6. Adversarial single-constraint failures from nonzero_D1e12 box
    p_fail_m = nonzero_D1e12_params()
    p_fail_m["m"] = "1e249"
    cases.append(("fail_m_below_sqrt_x", dict(parameters=p_fail_m, constraints=["pillar3.hm_le", "p7_10.arch_margin"], derive=derive)))

    p_fail_s = nonzero_D1e12_params()
    p_fail_s["n_d"] = "999999999998"  # s = 2 > 4*1e12 / 1e100000
    cases.append(("fail_s_above_rank_defect", dict(parameters=p_fail_s, constraints=["pillar1.hs_le", "p5_2.short_absorbed"], derive=derive)))

    p_fail_R = nonzero_D1e12_params()
    p_fail_R["R"] = "1e50520"
    cases.append(("fail_R_above_cancellation", dict(parameters=p_fail_R, constraints=["p47_1.cancellation", "pillar2.hcov"], derive=derive)))

    p_fail_cut = nonzero_D1e12_params()
    p_fail_cut["X0"] = "1e501"
    cases.append(("fail_strip_cutoff_below_X0", dict(parameters=p_fail_cut, constraints=["strip.eventual_domain"], derive=derive)))

    results = {name: call_probe(args) for name, args in cases}
    out = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "tool": "fvlt-fourier v0.9.0 scale_budget_probe",
        "standing": "Pointwise interval-arithmetic scalar checks on the 12-block Liu/Lean catalog (empirical scalar checks, not global witnesses)",
        "probes": results,
    }
    dest = Path(__file__).resolve().parent / "evidence" / "scale_budget_probes.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {dest} ({dest.stat().st_size} B), count={len(results)}")


if __name__ == "__main__":
    main()
