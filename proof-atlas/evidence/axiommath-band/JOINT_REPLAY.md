# AxiomMath’s rational theorem supplies the FVLT denominator-band bound

On 29 November 2026, Nucleus compiled `New.grh` from the pinned AxiomMath sources and applied FVLT’s converse theorem directly to its proof term. The resulting Lean declaration has no remaining hypotheses. For every Dirichlet character χ and every ε > 0, its signed Möbius sum on `x/2 < n ≤ x` with `(n,6) = 1` is `O(x^(1/2+ε))` as real `x` tends to infinity. Each fixed character and ε has its own implied constant. [Joint declaration](AxiomMathBand.lean) · [AxiomMath’s rational theorem](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/OneSidedBound.lean#L635-L649) · [FVLT transfer and replay instructions](BAND_PORT.md)

The upstream module compiled with Lean 4.36.0. The Lake run finished successfully with 31,288 build jobs. Mathlib’s release cache supplied its pinned outputs. The project and its Dedekind dependency compiled from source. Printing the axioms of `New.grh` and `Ratioque.CrystalBridge.allChiVCancellation_of_axiomMathGRH` yielded `[propext, Classical.choice, Quot.sound]` in both cases. [Upstream axiom output](RationalAxioms.log) · [Joint axiom output](AxiomMathBand.log)

## Kernel results

| Command | Result | Finished on 29 November 2026 (UTC) |
|---|---|---|
| `leanchecker -v New.Reduction.OneSidedBound` | Passed, exit 0 | 22:32:58 |
| `leanchecker -v AxiomMathBand` | Passed, exit 0 | 22:33:09 |

Each check replayed the target module’s declarations against its compiled imports. The stronger `leanchecker --fresh AxiomMathBand` attempts to replay all imported declarations into an empty kernel environment. That run was stopped at 22:32:15 UTC, exit 143, when the host had 1,581,636 kB of available RAM. An earlier concurrent upstream `--fresh` attempt was also stopped to release RAM. Both all-import checks are unverified in fresh mode. [Kernel receipt](KERNEL_REPLAY.log) · [Lean checker semantics](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanChecker.lean#L136-L145)

## Source and object fingerprints

| Input | Git commit |
|---|---|
| AxiomMath ERH | `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` |
| FVLT source of the port | `8370e7a4e1fb87caf50404b767b7d9af6c3eec19` |
| Lean compiler and checker | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| DedekindZetaZeroFree | `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` |

| Artifact | SHA-256 |
|---|---|
| `New/Reduction/OneSidedBound.olean` | `ca8ed4f69fe72a6e4d154d090def9429058b2714333e3ae5a1f078c013813b6d` |
| `AxiomMathBand.lean` | `8ad345ba564247f4b10589835477b5404729c43671b4a7ebcb3e45944038d645` |
| `AxiomMathBand.olean` | `809e0596fb3572d11d420ecb92c78d84433180edf2d262c8493861839da3ca5c` |
| `RationalAxioms.log` | `6e8bce0fe8dc7e85918811797187e80eb994c34fd1c2a315c2bb8cced95c0e3d` |
| `AxiomMathBand.log` | `b2a8c4dad9da3a0d50dfac3abe4fd5ad43d7586fe39cbe5e077f39a82ce75c84` |

The atlas edge uses the rational theorem. The upstream totally-real generalization has a separate source and assumption audit. AxiomMath credits Alpöge and Anthropic in its notice. A direct estimate using FVLT’s own geometry remains open. [Assumption audit](UPSTREAM_SOURCE.md) · [Upstream notice](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/NOTICE)
