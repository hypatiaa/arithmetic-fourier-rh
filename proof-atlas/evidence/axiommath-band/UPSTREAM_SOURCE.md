# The rational theorem and its external assumptions

The declaration used for the atlas route is `New.grh`. Its conclusion states nonvanishing of Mathlib's Dirichlet L-function for all characters to the right of one half, excluding the principal pole. The pinned source discharges the five arithmetic and geometric inputs at the rational profile, uses the rational Hecke-to-Dirichlet identity, and handles the pole-removed principal branch. The upstream notice credits Levent Alpöge's proof and Anthropic's readable rewrite. [Theorem](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/OneSidedBound.lean#L629-L649) · [Predicate](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/Statements.lean#L6-L8) · [Attribution](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/NOTICE#L1-L6)

| Input supplied at the rational profile | Pinned declaration |
|---|---|
| Standard divisibility | [hasStandardDataDivisibility_rat](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Derivatives/Vacuum/Divisibility.lean#L1280) |
| Integral vacuum | [hasIntegralVacuum_rat](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Derivatives/Vacuum/IntegralVacuum.lean#L698) |
| One-sided conjugate data | [hasOneSidedConjugateDatum_rat](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Derivatives/Vacuum/ConjugateDatum.lean#L2577) |
| Odd classes | [target2_oddClasses_rat](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Congruences/FirstOrder/TrianglePrimes.lean#L917) |
| Lower witness | [lowerWitness_rat](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Derivatives/Sharpness/BoundAttained.lean#L1734) |

## Source audit

GitHub's commit API identified `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` (tree `c772d6e67a05efd39040b3314d68b4b66c99d8f3`) and the pinned DedekindZetaZeroFree commit `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (tree `4268843188747315783cb036ae12f95a0f875048`). Mathlib is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The vendored class field theory sources are counted with DedekindZetaZeroFree. [Lake configuration](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lakefile.toml#L12-L19)

| Module examined | ERH source files | Dedekind dependency source files | Remaining distinct direct imports from Mathlib | Imports external.lean |
|---|---:|---:|---:|---|
| New.Reduction.OneSidedBound | 1,011 | 5,508 | 814 | No |
| main | 2,612 | 5,508 | 1,028 | Yes |

The scan followed source-level module imports and looked for the tokens `axiom`, `sorry`, `sorryAx`, `admit`, and `native_decide` after masking comments and strings. It found zero hits in the rational closure. For `main` it found the three axioms in `external.lean`, on lines 40, 60, and 84. These are source findings. The exact transitive axiom set of a compiled theorem is a separate kernel check. The import counts include modules supporting other declarations in the same imported file. [Literature assumptions](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/external.lean)

GitHub returned zero published releases, zero Actions runs for the ERH SHA, and zero check runs for that SHA at the time of this audit. The Dedekind dependency has its own Actions history. This records availability through the public GitHub endpoints queried.

To replay the source scan, run `python audit_imports.py <ERH-source.tar.gz> <Dedekind-source.tar.gz>` with GitHub's two source archives for the commits above. [Checker](audit_imports.py)
