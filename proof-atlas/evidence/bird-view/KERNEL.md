# What the kernel receipts cover

## H1 · The endpoint and the character statement

The original `Main.lean` gives `riemannHypothesis : RiemannHypothesis := rhOfAll`. On 30 November 2026 the original checkout used on Scout and the Git blob at the atlas pin on Membrane gave the same SHA-256 for this file, `017645ca448f2fd1f6fd5c4c2cb2c6e96e472725be13f6e180ca6e1574360939`. Scout’s toolchain file specifies Lean 4.33.1. Its Mathlib checkout resolves to `0df444a360eaa60ab8c11dca51a86af692955474`. [Original theorem](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Main.lean#L4) · [Mathlib definition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L185-L186)

Mathlib quantifies over every complex zero of `riemannZeta`, excludes `s = 1` and `s = −2(n+1)` for natural `n`, and concludes `s.re = 1/2`. The original `UpperTheory.EveryCharacter` quantifies over all nonzero natural moduli, all complex Dirichlet characters of each modulus, and all `s` with `s.re > 1/2`. It asserts nonvanishing when `χ ≠ 1 ∨ s ≠ 1`. The joint theorem `everyCharacter_eq_upper` identifies FVLT’s statement with that exact definition by `rfl`. [EveryCharacter](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicArithmetic/CharacterBoxes/EveryCharacter.lean#L13-L14) · [Joint Lean source](https://github.com/hypatiaa/FVLT/blob/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/farey-joint-433/Compose.lean#L17-L32)

## H7 · Extent of independent replay

The 27 November Scout receipt records 19 successful `leanchecker` invocations. They comprise 16 FVLT module checks, the joint `Compose` check against its existing imports, and two `--fresh` checks rooted at `CrystalBridgeConverse` and `FranelMertensBound`. The joint check took 890 seconds and recorded 19,492,800 KiB peak RSS. Its four theorems identify the character proposition and derive all-character cancellation, untwisted cancellation, and Franel growth using the imported original results. [Composition](https://github.com/hypatiaa/FVLT/blob/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/farey-joint-433/Compose.lean#L17-L32) · [Checker return codes](checks.txt)

The 23 November audit printed the following axiom list for the original theorem. The 27 November composition printed the same list for `allChi`, `rhOfAll`, and each of the four joint theorems. [Joint axiom output](Compose.log)

```text
'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**H7 remains open for a fresh replay of the full original import closure.** The two fresh roots cover FVLT modules and their dependencies. The joint check imports the compiled original `Main`. Neither the 19 return codes nor the three-axiom output records a fresh replay rooted at that `Main`. No new full replay was run for this audit.

| Evidence | SHA-256 |
| --- | --- |
| 19 checker return codes | `0c305818f1de3ad4ba668e5ee8a77ef4699f6d1ea800b784ccaf04aee1f217ae` |
| 23 November `compile_joint_433.log` | `9ad0f09a60c6c4cc344772f731a99a453be5d3f34efb7e7c75d73bb67206bcfb` |
| 27 November `Compose.lean` | `243b9f3aa21c3f3a8746a3f3a260109c3d6c02b4898a08548d03d834c639ffa5` |
