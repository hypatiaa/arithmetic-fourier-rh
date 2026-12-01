# R5 lower bounds at the certified zeta zeros

For every zero `ρ` of Mathlib’s `riemannZeta` with `0 < Im ρ < 10011`, the joined theorem proves both FVLT R5 lower bounds at rotation `t = −Im ρ`. The arithmetic energy and the prime-torus integral, each divided by `N(log N)^3`, have limsup at least

\[
\frac{2}{\pi^2\left|\rho\,\zeta'(\rho)\right|^2}.
\]

Mercuri and Mehta supply both the real part and the order of each zero in this range. The bridge converts meromorphic order one to a nonzero derivative and uses the FVLT convention `uZero t = 1/2 − it`. In particular, `uZero (−Im ρ) = ρ`. The result is a subsequential lower bound at actual zeros. An off-zero upper bound and an energy criterion that separates zero heights from other heights remain open.

## Source and replay

- [Bounded zero certificate](https://github.com/smmercuri/zeta/blob/af5c233dc3916fb515e39cd8c3902b1c7615c2bf/Zeta/Main.lean#L19-L31) supplies `Zeta.riemannHypothesisUpTo_10011` and `Zeta.simpleZerosUpTo_10011` from the generated certificates at tag `v1-1e4`.
- [FVLT R5 resonance](https://github.com/hypatiaa/FVLT/blob/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/energy-extensions/R5SimpleZeroResonance.lean#L1580) supplies the arithmetic lower bound and its torus form.
- [Order and rotation bridge](R5MeromorphicOrderBridge.lean) and [joined theorem](R5CertifiedHeight10011.lean) connect these results in one Lean environment.
- The [replay receipt](REPLAY.txt) and [axiom audit](AxiomAudit.lean) record the checks at Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The bounded certificate entry point, original R5 resonance module, order bridge, and joined module each passed Lean’s kernel replay against their imports. The seven audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction

On Linux, use Git, Python 3, and Lean 4.35.0 with Lake on the path. The driver verifies the certificate and Mathlib revisions and the SHA-256 of each FVLT import. It rebuilds the FVLT imports and the joined proof in a temporary directory.

```sh
git clone --branch v1-1e4 --single-branch https://github.com/smmercuri/zeta.git
git clone https://github.com/hypatiaa/arithmetic-fourier-rh.git
git -C arithmetic-fourier-rh checkout 31bfdbcdce46e9c3d402a3b38a1beaf0ed490311
git clone https://github.com/hypatiaa/FVLT.git
git -C FVLT checkout 8370e7a4e1fb87caf50404b767b7d9af6c3eec19
python3 /path/to/r5-certified-zeros/replay.py zeta arithmetic-fourier-rh FVLT --build-certificate
```

The optional `--build-certificate` builds `Zeta.Main` from the pinned repository. Set up the upstream Mathlib cache in advance if desired. Omit the flag if `Zeta.Main` is already built on the exact pin. The source build for the published 10011 height includes the certificate data and uses the kernel tier. See the [upstream build and trust notes](https://github.com/smmercuri/zeta/tree/af5c233dc3916fb515e39cd8c3902b1c7615c2bf#readme) and the [package hashes](SHA256SUMS.txt).
