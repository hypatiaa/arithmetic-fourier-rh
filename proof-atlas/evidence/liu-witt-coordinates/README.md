# Liu’s Witt coordinates

For a marked column (f_j) in Liu’s §14.1, set (d_j=gf_j-f_j). The pairings with (e_i) read the dual coordinates of (d_j). In the glued basis, the pairing with (z) reads (-a_0-Nt), where (a_0) is the coefficient of the glued column and (t) is the raw (z) coefficient. Therefore the rational (z) coordinate (t+a_0/N) vanishes. Lean verifies the coordinate change in both directions and verifies this elimination. [Coordinate proof](LiuWittReadout.lean#L133) · [Liu, §8.1](https://arxiv.org/pdf/2611.38136v1#page=60)

Norm preservation and definiteness of (X_0) make the (X_0) component vanish. Over a CM number field, Lean proves that the difference lies in the isotropic top span (A). The result uses the equality of the marked pairings and norm preservation. [CM theorem](LiuWittReadout.lean#L195)

The open step in this formalization is the descending estimate on the top covectors for Liu’s actual orbit family. Once the later covectors agree, the chosen real unipotent reduction must preserve the current coefficient and bound its absolute value below one at every complex embedding. The field-norm lemma forces an integral coefficient with that property to vanish. [Field-norm proof](LiuIntegralRigidity.lean#L13) · [Liu, §14.1](https://arxiv.org/pdf/2611.38136v1#page=146)

Membrane compiled both modules with warnings treated as errors and replayed both in the Lean 4.35.0 kernel against Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The eight audited Witt declarations and two rigidity declarations use only `propext`, `Classical.choice`, and `Quot.sound`. There are no RH or GRH hypotheses. [Witt axiom audit](witt2.build.log) · [Rigidity axiom audit](rigidity2.build.log)

| Lean source | SHA-256 |
| --- | --- |
| `LiuWittReadout.lean` | `5db49e4d8b6cfdc082a078a0cac7b0a8e70f5f962dd35d80fdd9490d2245c2cd` |
| `LiuIntegralRigidity.lean` | `b87bc1dc30f34ffbb067388820c0062c95d8746cf1d17003031d1efcc4efb15d` |
