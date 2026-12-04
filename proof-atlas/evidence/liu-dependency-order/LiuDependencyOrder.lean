/-
LiuDependencyOrder.lean  v0.1, 1 December 2026, skeleton seat (Claude Opus 5.5).

Circularity check of Liu, arXiv:2611.38136v1, "On a complete written proof of the
Riemann Hypothesis" (sha256 b2a90132…). The question: Prop 28.2 (p. 304) says its hypotheses
"are verified in Sections 38.1 and 38.3", while §38 applies Prop 28.2's twist ξ_κ. Is the
order of choices circular?

What this file proves: the use-graph below, transcribed by hand from the cited pages, admits
a strictly increasing rank along every edge. So it has no directed cycle.

What it does NOT prove: that the transcription is complete or faithful to the paper, or that
any mathematical step of the paper is correct. The edges are a reading, listed with pages.

Core Lean only (no Mathlib). No recursive `def`s (replay-436 rule).
-/

namespace LiuDependencyOrder

/-- Steps of the paper involved in the Prop 28.2 / §38 interface. -/
inductive Node where
  /-- §4.3: tame characters ω_w of exact order q₂ on the old places S_M. -/
  | levelCharacters
  /-- §27.3, Lemma 26.1, §28.4: auxiliary-prime construction, exponent lemma, determinant bounds. -/
  | auxPrimeMachinery
  /-- §30, eq. (85), p. 322: untwisted norm identity with constant c_p > 0. -/
  | normIdentity85
  /-- §30.2.1: nonvanishing of the Hecke L-functions at one. -/
  | nonvanishingAtOne
  /-- §38.2, p. 450: general lemmas (field of definition by Baire; invariant lattice; scalar extension). -/
  | generalLatticeLemmas
  /-- §38.1, p. 448: a_p = F_{p,∅}(1) > 0, fixed before the auxiliary places (untwisted, Q = ∅). -/
  | augmentationPositive
  /-- §38.3, p. 451: ϑ(g₀) ≠ 1 from the nontrivial residue character at the old place w*. -/
  | inertiaNontrivial
  /-- Prop 28.2, p. 304: one auxiliary twist for the Selmer and norm tests. -/
  | prop28_2
  /-- §38.3, p. 452: the torus character ξ_κ selected through Prop 28.2. -/
  | twistXi
  /-- §38.3, p. 452: twisted Selmer and norm valuation bounds for η = ξ_κ^j. -/
  | twistedBounds
  /-- §32, p. 341: bound (RB1) for the raised systems (uses the §38.2 scalar-extension lemma). -/
  | raisedSystemsRB1
  /-- §§38.4–38.6: clearing, projected pairings, heights of critical values and exchange product. -/
  | criticalHeights
  /-- Prop 44.3: spanning vectors with one clearing scalar per place. -/
  | prop44_3
  /-- §45: proof of Prop 5.2 (determinant estimate by the product formula). -/
  | prop5_2
  deriving DecidableEq, Repr

open Node

/-- Position in the order of choices (the proposed topological order). -/
def rank : Node → Nat
  | levelCharacters => 0
  | auxPrimeMachinery => 1
  | normIdentity85 => 2
  | nonvanishingAtOne => 3
  | generalLatticeLemmas => 4
  | augmentationPositive => 5
  | inertiaNontrivial => 6
  | prop28_2 => 7
  | twistXi => 8
  | twistedBounds => 9
  | raisedSystemsRB1 => 10
  | criticalHeights => 11
  | prop44_3 => 12
  | prop5_2 => 13

/-- `(a, b)` means "b uses a". Each edge cites where the use is stated. -/
def edges : List (Node × Node) :=
  [ (normIdentity85, augmentationPositive)        -- p. 448 "Positivity follows from (85)"
  , (nonvanishingAtOne, augmentationPositive)     -- p. 448 "nonvanishing at one in Section 30.2.1"
  , (levelCharacters, inertiaNontrivial)          -- p. 451 residue character nontrivial at w*
  , (auxPrimeMachinery, inertiaNontrivial)        -- p. 451 determinant bounds of §28.4 at g₀
  , (augmentationPositive, prop28_2)              -- p. 304 hypothesis "nonzero augmentation"
  , (inertiaNontrivial, prop28_2)                 -- p. 304 hypothesis "ϑ(g₀) ≠ 1"
  , (auxPrimeMachinery, prop28_2)                 -- p. 304–305 proof uses §27.3, Lemma 26.1
  , (prop28_2, twistXi)                           -- p. 452 "Proposition 28.2 … selects a single torsion tuple"
  , (twistXi, twistedBounds)                      -- p. 452 bounds for η = ξ_κ^j
  , (prop28_2, twistedBounds)                     -- p. 452 "Proposition 28.2 gives the following bounds"
  , (generalLatticeLemmas, raisedSystemsRB1)      -- p. 341 "scalar-extension inequality of Section 38"
  , (twistXi, raisedSystemsRB1)                   -- p. 341 ψ is the power of the auxiliary character
  , (twistedBounds, criticalHeights)              -- §§38.4–38.6
  , (raisedSystemsRB1, criticalHeights)           -- clearing operator, §38.4
  , (criticalHeights, prop44_3)                   -- Prop 44.3 inputs
  , (prop44_3, prop5_2)                           -- §45
  , (twistXi, prop5_2)                            -- §45 uses ξ_κ at each place
  ]

/-- Every edge goes strictly forward in the order of choices. -/
theorem edges_forward : ∀ e ∈ edges, rank e.1 < rank e.2 := by
  decide

/-- The general lemmas of §38.2 and the untwisted inputs use nothing produced by Prop 28.2. -/
theorem no_twist_feeds_hypotheses :
    ∀ e ∈ edges, e.2 = augmentationPositive ∨ e.2 = inertiaNontrivial ∨ e.2 = generalLatticeLemmas →
      rank e.1 < rank prop28_2 := by
  decide

/-- A directed path of length ≥ 1 along `edges`. -/
inductive Path : Node → Node → Prop where
  | single {a b : Node} : (a, b) ∈ edges → Path a b
  | cons {a b c : Node} : (a, b) ∈ edges → Path b c → Path a c

/-- Rank strictly increases along any path. -/
theorem Path.rank_lt {a c : Node} (h : Path a c) : rank a < rank c := by
  induction h with
  | single hab => exact edges_forward _ hab
  | cons hab _ ih => exact Nat.lt_trans (edges_forward _ hab) ih

/-- No directed cycle: no step depends, directly or indirectly, on itself. -/
theorem acyclic (a : Node) : ¬ Path a a := fun h => Nat.lt_irrefl _ h.rank_lt

/-- In particular Prop 28.2 does not depend on its own output ξ_κ. -/
theorem prop28_2_not_after_twist : ¬ Path twistXi prop28_2 := fun h => by
  have := h.rank_lt
  simp [rank] at this

end LiuDependencyOrder
