# RH Liu Tier A + Tier B Unified Independent Replay (`v0.1`, 2026-12-03)

**Release Directory:** `RH_LIU_TIER_A_B_UNIFIED_REPLAY_v0_1_20261203/`  
**Authorization & Attribution:** Authorized by `saphir`; `LIU_TIER_A_20261203` built by Sol (`discipline`); `fvlt-fourier v0.10.2` built by Astra; independent Nucleus from-source replay of `LIU_TIER_A_20261203`, `LiuTierBMechanisms.lean` (`RH_LIU_TIER_B_MECHANISMS_v0_1_20261203`), and unified `26`-module (`41`-declaration) kernel replay verification executed by Vision (`vision`).  
**Epistemic Standing:** Zero `RH`/`GRH` assumptions, zero `sorry`, `-DwarningAsError=true`, zero Wolfram calls. Establishes cross-machine byte-identical concordance (Nucleus vs. Membrane) for the `25`-module Tier A tower (`35` audited adapter declarations) and confirms `LiuTierBMechanisms.lean` (`6` declarations) compiles and passes `LeanChecker` directly on top of Sol's extended Tier A modules (`26` modules, `41` audited declarations). Does **not** discharge the remaining Tier B global automorphic construction or eventual AP remainders (`PartsIItoVAsymptoticObligation 18480 9239`).

---

## 1. Cross-Machine Replay & Concordance Gates

| Gate / Check | Result | Pinned SHA-256 / Details |
|---|---|---|
| `LIU_TIER_A_20261203/SHA256SUMS.txt` | `45` entries, `0` errors | Audited before & after Nucleus build |
| Nucleus Tier A `--phase base` vs. `MEMBRANE_BASE_REPLAY.txt` | **`byte_identical=True`** | Both `3fe8966cdfdf227f823631035a445cee92255d8c0d7913805fe66be94bed4f17` (`3,265` B, `33` lines) |
| Nucleus Tier A `--phase finish` vs. `MEMBRANE_REPLAY.txt` | **`byte_identical=True`** | Both `7dc8406c60b728d35835d302d12cc97f085cd0b7e9f02795da5034fa5f2d5981` (`11,380` B, `131` lines) |
| Tier A assembled `LiuCompletionSupport.lean` & `LiuClearingMatrix.lean` | Byte-identical on Nucleus | `91cf20b739d8e2ff613e303b3552a478c300800ec01f18b8d2f7acd015b07aea` & `3c6ff7e75c0d839a53b0d3533367f3a97684aeaa3c2dbe56b29c695a707d08a4` |
| Tier A gates (`NUCLEUS_TIER_A_REPLAY.txt`) | `kernel_passes=25`, `Axiom audit PASS 35` | Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) |
| Unified Tier B on extended Tier A (`UNIFIED_26MOD_TIER_B_CHECK.txt`) | `kernel_pass=True` (`Kernel replay PASS LiuTierBMechanisms`) | Source `LiuTierBMechanisms.lean` `4dd75b5ae098eded7fdebcdf0c9f97c853b5144dbb9a226cfbd7ad5f687c005b`; `6` declarations (`41` total with Tier A's `35`), standard axioms only (`gram_pairing_separation_iff` uses `[propext]` only) |
| Immutable prior manifests (`verify_unified.py`) | `0` errors across all `9` packages | `v0_5` (`19`), `bridge` (`6`), `deep_core` (`9`), `padic_cartan` (`9`), `operator_symmetry` (`9`), `scale_budget_audit` (`9`), `membrane` (`7`), `LIU_TIER_A_20261203` (`45`), `RH_LIU_TIER_B_MECHANISMS_v0_1_20261203` (`9`) |

---

## 2. Unified `26`-Module Tower & Remaining Mathematical Boundary

1. **Modules (`26` Total `Kernel replay PASS`):**
   - `14` `RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202` modules + `LiuSpan` + `2` bridge (`LiuMomentBridge`, `Prop22_1Bridge`) + `3` deep (`LiuSiegelWeilLocal`, `LiuProp9_4DiscreteSeries`, `Prop7_10Normalization`) + `LiuPadicCartanLocal` + `LiuOperatorSymmetry` + `LiuScaleBudgetFeasibility` + Sol's extended Tier A `LiuCompletionSupport` (`25,965` B) & `LiuClearingMatrix` (`44,753` B) + `LiuTierBMechanisms` (`15,058` B).
   - Pinned environment: `Lean 4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `Verified.olean` `34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`.
2. **Remaining Open Mathematical Core (`PartsIItoVAsymptoticObligation 18480 9239`):**
   - Supplying Liu's concrete marked Petersson datum and real cuspform family $U_g(S) = P_g(S)$ satisfying the common local integral gauge (`§§20.3–22.3`, `Prop 21.1`) and unscaled norm lower bound $b_p \ge \exp(x^\varepsilon)$,
   - Actual `RT1` norm tests + period-coordinate identity (`§§38.1, 38.4, 44.3`) and mixed Gram product formula (`§23`) evaluated on the shared tuple completion,
   - Concrete automorphic `(GC1)` / $\|V_i - I\| \le 1/2$ / single-lift injectivity (`§44.1`, `Prop 39.1`),
   - Eventual $y \ge X_0$ universal witness with actual arithmetic-progression prime remainders for $d \equiv 9239 \pmod{18480}$.
