# AxiomMath's rational statement and the FVLT band

On 29 November 2026 Nucleus compiled the literal equality between AxiomMath's rational zero-free predicate and `Ratioque.CrystalBridge.EveryCharacter` by `rfl`. It also compiled the conditional transfer from that exact AxiomMath predicate to the FVLT Möbius band for each modulus and character as the real cutoff tends to infinity. The band ranges over integers in `(x/2, x]` coprime to six. For every ε > 0 its absolute value is O(x^(1/2+ε)) as x → ∞. The implied constant may depend on the character and ε. Both the untwisted and the conductor-four cases are included. [Predicate identity](RationalPredicate.lean) · [Conditional transfer](RationalBandTransfer.lean)

The test used Lean 4.36.0 and AxiomMath's pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All ten new or recompiled modules passed `leanchecker`; a second clean run of `replay_band.sh` from the two public pins also passed all ten checks. The predicate identity, the ported FVLT converse, and the conditional transfer each reported only `propext`, `Classical.choice`, and `Quot.sound`. The receipt identifies the source inputs and all ten checker results. [Port verification](PORT_VERIFICATION.log)

The full arithmetic-Fourier file includes proofs unrelated to the reciprocal contour integral that encounter compatibility errors under Lean 4.36. The extraction script verifies the exact 4.35 source hash, retains six complete analytical fragments and the original `probe_re` projection lemma from a seventh, and changes the single `import Verified` in C4 to `import PerronForC4`. The proofs of the general contour-shift estimate, smoothing, unsmoothing, and C4's conclusion retain their original bodies. The crystal bridge, C1–C3, and the converse assembly are byte-identical to the pinned FVLT copies. [Extraction script](prepare_perron.py) · [Original FVLT sources](https://github.com/hypatiaa/FVLT/tree/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/farey-character-bridge)

The companion `AxiomMathBand.lean` applies the same converse to the actual `New.grh` proof. Its additional dependency is the compiled object for `New.Reduction.OneSidedBound`. The conditional-transfer receipt certifies the implication with an explicit hypothesis. A joint receipt must additionally show a successful compilation of `AxiomMathBand.lean` and the axiom output for its theorem. [Joint source](AxiomMathBand.lean) · [Rational theorem](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/OneSidedBound.lean#L635-L649)

## Reproduce

Use a checkout of AxiomMath at `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` with its pinned Lake dependencies and Mathlib cache. The FVLT checkout must contain commit `8370e7a4e1fb87caf50404b767b7d9af6c3eec19`. Run from a shell with `lake`, `git`, and Python 3 available.

```bash
bash replay_band.sh /path/to/erh-totally-real /path/to/FVLT /path/to/new-port-build
```

For the joint theorem, first build the upstream target in the AxiomMath checkout, then run the same script with a different fresh output path and `--joint`.

```bash
lake build +New.Reduction.OneSidedBound:olean
bash /path/to/replay_band.sh /path/to/erh-totally-real /path/to/FVLT /path/to/new-joint-build --joint
```
