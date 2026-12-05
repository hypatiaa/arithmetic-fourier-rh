"""Export outward rational boxes for the first half-unit Sage panel."""
import hashlib
import json
from pathlib import Path
from runpy import run_path

from sage.all import ZZ


def main():
    context = run_path(str(Path(__file__).with_name("smoothed-phase-aware-sage.py")))
    q, B, C, J = (context[name] for name in ("q", "B", "C", "J"))
    H, lf = (context[name] for name in ("H", "lf"))
    m = 36
    center_re, offset, radius, outer = map(q, ("19/20", "-7/4", "27/100", "18/25"))
    _, _, _, coefficients, _, model = context["taylor_model"](center_re, offset, radius, outer, m)
    Q = 10**10

    def ceil_bound(x):
        return int((abs(x) * Q).upper().ceil())

    def bounds(x):
        return [int((x * Q).lower().floor()), int((x * Q).upper().ceil())]

    rows = []
    for k in range(1, m):
        z = coefficients[k] * B(q("19/20"))**k
        a, b = ceil_bound(z.real()), ceil_bound(z.imag())
        rows.append([a, b, int(ZZ(a*a + b*b).isqrt()) + 1])

    root = (2 * B.pi() * J / m).exp()
    samples = [lf(C(center_re, H + offset) + radius * root**j) for j in range(m)]
    digest = hashlib.sha256("\n".join(map(str, samples)).encode()).hexdigest()
    assert digest == model["samples_sha256"]
    print(json.dumps(dict(scale=Q, weighted=rows,
        cap_total=sum(row[2] for row in rows),
        constant_re=bounds(coefficients[0].real()), constant_im=bounds(coefficients[0].imag()),
        cauchy_sup_upper=str(context["analytic_bound"](center_re, H + offset, outer).upper()),
        model=model, samples=[dict(index=j, re=bounds(z.real()), im=bounds(z.imag()))
                              for j, z in enumerate(samples)]), indent=2))


if __name__ == "__main__":
    main()
