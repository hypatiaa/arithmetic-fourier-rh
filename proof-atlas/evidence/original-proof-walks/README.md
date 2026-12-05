# Original-proof paths in the 29 November atlas update

The Proof Atlas now follows the metaplectic and finite Weil constructions, the supply and use of the slope bounds, and four paths involving Weil–Deligne or Deligne–Ribet declarations. These walks share vertices with the previous original-proof routes. The 720-tooth gearbox comparisons are displayed as dotted edges.

## Source and direction

All original declarations are pinned to Tomas Ortega's extracted Lean tree at **a6ac91a412dcbaab31801355ec5707024a71bf65**. The graph records a direct reference from a declaration to a constant in its elaborated type or value. The viewer walks in reverse, from a dependency to its user. A structure or definition near the final theorem may therefore be present through its type. A path establishes use in this build. A claim about necessity would require a separate argument.

The three receipts contain 87 distinct declarations in 60 source files and 86 distinct directed kernel references. We checked the references against the original project_edges.tsv export. The slope receipt also records which edges appeared in the supplied shortest-path listing and the source occurrence where located. The list of shortest paths is a subset of the full edge export. [Weil receipt](weil_walk.json) · [Slope receipt](slope_walk.json) · [Deligne receipt](deligne_paths.json)

## Weil representation and the gearbox

The real Gaussian leads to the two-element metaplectic cover. The nonidentity kernel element acts by minus the identity. A second path follows the character relating two splittings into the real Howe duality input. A third follows the finite Weil representation from its lattice-intertwiner identity into the theta distribution. The metaplectic statement also has an outgoing path through the theta-input constructor. [Double cover](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#weil-cover) · [Splittings](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#weil-splittings) · [Finite Weil representation](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#weil-finite)

The general gearbox cube is kernel-checked for every wheel size at least two. At 720 Nucleus replay verifies the exact Gauss sum and the normalized operator identity $U^{12}=\omega^{360}I=-I$. This matches the arithmetic scalar in Proposition 8.39. The wheel-to-lattice intertwiner and physical double-cover identification remain open. [Lean theorem](https://github.com/hypatiaa/FVLT/blob/015c535c505e6eb8bfa3c8e2a10e1f68f31b67ac/Lean/projects/gearbox-gauss/at-720/GearboxGauss720.lean#L229) · [Nucleus replay](https://github.com/hypatiaa/FVLT/blob/015c535c505e6eb8bfa3c8e2a10e1f68f31b67ac/Lean/projects/gearbox-gauss/at-720/NUCLEUS_REPLAY.log) · [Gearbox statement comparisons](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#weil-gearbox) · [Locked Proposition 8.39](https://github.com/hypatiaa/FVLT/blob/04d014ca82ea0b94a0181de63e267f4e271c23b0/skills/fvlt/kernel_v3_5_0.md#L4125-L4129)

## Slope and height

The frame theorem uses **slope_inequality_mean** at line 292. The concrete data supply SlopeIneq and HHBound through linkCore. On the consumer side Ga_bound5 takes both as hypotheses at line 115 and uses them at lines 127–128. The two paths reach the same vertex, **UpperTheory.Top.zero_free_all_of_green_v_win**. A separate branch shows gapA and ch_core as inputs to core_gm. [Frame proof](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/TheoremFSharp.lean#L292) · [Ga_bound5](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean#L115) · [Supplier](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#slope-data) · [Consumer](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#slope-consumer)

## Deligne paths and the Mertens pen

The theorem **WD.charPol_monic** proves that the characteristic polynomial at a Weil element is monic. The seven references to the top are charPol_monic → extDim → recTExists → everyCharacter_of_row → everyCharacter → allChi → rhOfAll → riemannHypothesis. Other walks trace the WD record, the epsilon-factor predicate through IsRec and Galois compatibility, and Siegel–Klingen–Deligne–Ribet through the automorphic window. [Characteristic polynomial](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#deligne) · [Epsilon factors](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#deligne-epsilon) · [Deligne–Ribet](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#deligne-ribet)

The Mertens readouts on the crystal and rosette walks now link to the published pen v0.2. The four-correlation walk continues to identify the uniform square-root-scale shell estimate as open. [Mertens pen](https://hypatiaa.github.io/FVLT/viewers_latest/mertens_pen_viewer_v0_2.html) · [Four-correlation walk](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#four-correlation-shell)

## Reproduction

Run **python verify.py** to check the pinned source bytes and declaration lines. To verify from a local original-proof checkout and the original kernel graph, run **python verify.py --sources /path/to/extracted/lean/src --edges /path/to/project_edges.tsv**. [Verifier](verify.py)
