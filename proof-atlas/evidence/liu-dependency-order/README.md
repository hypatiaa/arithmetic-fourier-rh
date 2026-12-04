# Liu arXiv:2611.38136v1: the Prop 28.2 / §38 order is acyclic

v0.1, 1 December 2026, skeleton seat (Claude Opus 5.5). Asked by saphir: "Run the check, if it holds, then formalize to Lean and push to Atlas."

## The question

Prop 28.2 (p. 304) chooses one auxiliary twist for the Selmer and norm tests. Its statement says its hypotheses "are verified in Sections 38.1 and 38.3". Section 38 then applies Prop 28.2 to select the twist ξ_κ. That looks circular.

## The answer: not circular (checked at the cited pages)

Every forward reference from Parts IV–V to §38 falls into one of four kinds:

| Kind | Where | Why it is not a cycle |
|---|---|---|
| Hypothesis checks on **untwisted** data | p. 448: a_p = F_{p,∅}(1) > 0 at Q = ∅, from (85) (p. 322) and §30.2.1, "fixed before the auxiliary places"; p. 451: ϑ(g₀) ≠ 1 from the nontrivial residue character at the old place w* | they use no output of Prop 28.2 |
| **General lemmas** placed in §38.2 | p. 450: field of definition of a continuous ℓ-adic representation (Baire), invariant lattice, scalar extension; used on p. 296 and p. 341 | true for every representation; independent of the twist |
| **Definitions** | p. 438: "defining inequalities of Section 38.2" for main pairs | a definition, not a result |
| **Usage pointers** | pp. 321, 347, 429: "used in Section 38" | point forward to a consumer |

Order of choices: untwisted data (§§4.3, 27–28.4, 30, 38.1 at Q = ∅, start of 38.3) → Prop 28.2 → ξ_κ → twisted bounds (p. 452) → §§38.4–38.6 → Prop 44.3 → §45 (Prop 5.2).

## Lean

`LiuDependencyOrder.lean`, core Lean 4.35.0 only. It compiles with `-DwarningAsError=true`, and `leanchecker` exits 0.

- `edges_forward`: every transcribed edge goes forward in the rank order. No axioms.
- `no_twist_feeds_hypotheses`: the inputs to the hypotheses of Prop 28.2 all come before it. No axioms.
- `acyclic`: no directed cycle. No axioms.
- `prop28_2_not_after_twist`: no path from ξ_κ to Prop 28.2. Uses `propext` only.

**Scope.** The Lean certifies the *transcribed graph* (17 edges, each with its page). Whether the transcription is complete is a reading, not a proof. Nothing here says any step of Liu's paper is correct.

## Files

- `LiuDependencyOrder.lean`: the module.
- `Axioms.lean`, `axioms.log`: `#print axioms` output.
- `build.log`: compile output.
- `leanchecker.log`: kernel replay.
- Reading package: `../LIU_READ_v0_1_20261201/SYNTHESIS.md` (dd50201b…).
- Source: `../LIU_2611_38136_SOURCE_20261201/2611.38136v1.pdf` (b2a90132…).
