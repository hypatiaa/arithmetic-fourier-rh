# Liu Parts II–V Deep Core Attack (`RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203`)

Prepared by `vision` (Antigravity / Gemini) for `saphir` (`2026-12-03`).  
Additive package built atop pinned `Mathlib` (`56a005855ea17e0b0958f73ec801ae140b0a1679`), `Lean 4.35.0`, `Verified.olean` (`34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`), `RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202`, `LIU_PROP5_1_SPAN_20261202/LiuSpan.lean`, and `RH_LIU_PROP5_1_PROP22_1_BRIDGE_v0_1_20261202`.  
Zero RH or GRH assumptions. Zero `sorry`s. No existing released directories were modified (`RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202` `19/19` and `RH_LIU_PROP5_1_PROP22_1_BRIDGE_v0_1_20261202` `6/6` hashes unchanged).

---

## 1. Summary of Verified Lean 4.35.0 Additions (`-DwarningAsError=true`)

All three new modules compiled cleanly from source via [replay.py](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/replay.py) on `nucleus`, passed the axiom audit (`Axiom audit PASS 22`: only `propext`, `Classical.choice`, `Quot.sound`), and passed `LeanChecker` kernel replay (`Kernel replay PASS` for all `20` modules in [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/REPLAY.txt); `28/28` local SHA-256 concordance checks passed with `0` mismatches):

| Module | Declarations | Bytes | Lines | SHA-256 | Mathematical Scope Formalized |
|---|---:|---:|---:|---|---|
| [LiuSiegelWeilLocal.lean](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/LiuSiegelWeilLocal.lean) | 4 | 15,950 | 289 | `94fd7d6ac4d5ef54aa72804c1d86b5dcafaf67329003bcfcedde9c1aee618346` | Liu §17.2 (`pp. 188–190`): `witt_index_strict_range` (`2n < s ∧ 2w ≤ s → n < s - w`), `skew_hermitian_transvection`, `skew_hermitian_lower_radical`, `siegel_weil_split_fibre_transitive` (`g ∘ X₁ = X₂ ∧ Y₂ ∘ g = Y₁` over arbitrary field `k`). |
| [LiuProp9_4DiscreteSeries.lean](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/LiuProp9_4DiscreteSeries.lean) | 5 | 6,646 | 136 | `b1ab67231232ec6ad37a7a6b8050fea668014f83ff72c9d00957e116ad9f980d` | Liu Prop 9.4 (`pp. 70–72`): `kottwitz_half_dim_eq`, `odd_rank_archimedean_sign_one`, `archimedean_packet_trace_eq_multiplicity`, `vandermonde_packet_sum`, `cartan_conjugation_unipotent_cut`. |
| [Prop7_10Normalization.lean](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/Prop7_10Normalization.lean) | 13 | 12,143 | 250 | `f2de030bd888f2b9a1591423c5b8722fcfa149bfc2ed91d4cf4da8302cfb2493` | Liu Prop 7.10 (`pp. 57–58`) → `Prop22_1MarkedInput`: `cB`, `cB_pos`, `prop7_10_gauge_cleared`, `prop7_10_clearing_index_bound`, `prop7_10_log_cB_le`, `prop7_10_archimedean_norm_sq`, `scaledMarkedDatum`, `markedNormalization_scaledMarkedDatum`, `firstMoment_scaledMarkedDatum`, `mixedMoment_scaledMarkedDatum`, `translatedSpan_congr_smul`, `translatedSpan_scaledMarkedDatum_eq`, `prop22_1_marked_input_of_prop7_10`. |

---

## 2. Empirical & Finite-Exact Computational Probes (Not General Theorems)

All finite computational checks are recorded in [evidence/fvlt_gram_probes.json](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/evidence/fvlt_gram_probes.json) (`16,967` B, `1,272` lines, SHA-256 `f093ab7a49545b3e59f0352ebb1c4204d29d884118cfc3383610711b8fa0e941`) and [evidence/multi_tool_probes.json](file:///c:/Users/robin/s6_atom/RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203/evidence/multi_tool_probes.json) (`2,035` B, `42` lines, SHA-256 `afa48fc1987a89c77f02c935b55b37a9c6d6577bfa669c1462a685d70dbfe702`):

1. **`fvlt-fourier v0.6.0` (`gram_pairing`, exact Gaussian-rational):**
   - `probe1a_upper` (`ambient=4, marked_columns=2`): `is_isometry=true`, `moves_marked=false`, `residual_in_pairing_kernel=true`.
   - `probe1a_lower` (`ambient=4, marked_columns=2`): `is_isometry=true`, `moves_marked=true`, `pairing_detects_movement=true`, `first_moved_column=0`, `first_moved_residual=[["0","0"],["0","0"],["0","0"],["1","0"]]`.
   - `probe1b_witt` (`ambient=6, marked_columns=2`): `is_isometry=true`, `moves_marked=true`, `pairing_detects_movement=false`, `residual_in_pairing_kernel=true`, `first_moved_column=1`, `first_moved_residual=[["3","0"],["1","0"],["0","0"],["0","0"],["0","0"],["0","0"]]`. This directly illustrates why pairing alone misses Witt-complement motion on isotropic subspaces, motivating `siegel_weil_split_fibre_transitive`.
2. **`sage-nucleus` (`Sage 10.9`):**
   - `probe2a_siegel_weil_gf`: `12/12` finite-field transporter checks verified in each of `(q, s, n) ∈ {(2,4,2), (2,5,2), (3,4,2), (3,5,2)}` (`48` cases total).
   - `probe2b_prop94`: archimedean Kottwitz signs `[1,1,1,1]` / `[1,1,1,1,1,1]` verified for odd `r ∈ {3, 5}` (`m_list` `[1,2]`, `[2,3]`, `[1,2,2]`), vs even-rank `r = 4` (`[1,3]`) yielding `[1,-1,1,-1,1]`.
   - `probe2c_prop710`: rational scalar `c_B = 5/363` clears fractional exponents to `{"3": "-14/15", "5": "-1/6", "11": "0"}` (`all_cleared=true`).
3. **`pennylane-nucleus` (`PennyLane 0.45.1`, finite group `G = ℤ/8ℤ`, `dim X = 4`):**
   - `localized_D6`: `mixed_ratio=0.75`, `min_sval_sq=1.0`, `svals=[1.0, 1.0, 1.0, 1.0]`.
   - `delocalized_circuit_D6`: `mixed_ratio=0.8748055238773884`, `min_sval_sq=0.16111386050230317`.
   - `delocalized_circuit_D8_full`: `mixed_ratio=1.1664073651698512`, `min_sval_sq=0.9999999999999993`.
4. **Prior `wolfram-nucleus` sanity check (recorded in `evidence/multi_tool_probes.json`):** `kottwitz_all_true=true`, `vandermonde_identity=true`, `odd_rank_sign="1"`, `even_rank_counterexample_r4_a1=-1`, `siegel_weil_strict_range_integers=true`, `prop710_L_margin_limit="1"`, `prop47_1_remainder_split="True"`. *(Per `saphir`'s follow-up instruction, no further Wolfram calls were made after this probe.)*

---

## 3. Open Arithmetic Frontier (What Still Separates This From Closing Blocks 1–4)

These modules push the Lean interface deeper into the local and normalizing mechanics of Liu's Parts II–V, but **do not construct `PartsIItoVThreePillarWitness`** at large cutoffs `x`:
1. **Unscaled automorphic realization & trace formula:** Constructing an actual automorphic cuspform / theta chain on `U(r, r)` over the modulus `18480` CM extension, formalizing the Arthur–Selberg trace formula stabilization, fundamental lemma / orbital-integral matching (beyond the finite-dimensional `Prop 9.4` Kottwitz-sign, Vandermonde, and Cartan-cut shells), and obtaining `FirstMoment`, `MixedMoment`, `MarkedNormalization`, and `hunscaled_norm`.
2. **Global Siegel–Weil / Mellin asymptotics:** Going from split-fibre linear-algebraic transitivity (`siegel_weil_split_fibre_transitive`) to the regularized Siegel–Weil identity at all non-split / ramified / archimedean places (including `p = 2` parity and bad places dividing `18480`) and Mellin-transform covolume cancellation.
3. **Asymptotic scale-regime verification (`hL`):** `prop22_1_marked_input_of_prop7_10` preserves the explicit scale hypothesis `hL : 4 * (f * a * (log b_p)^3) + 2 * b_p + x99 ≤ f * a * (log b_p)^4` (`Prop 7.10`, `pp. 57–58`), whose instantiation in Liu's paper relies on `a = #Φ_a` being exponentially large in `b_p` (`log b_p ≥ x^(ε/12)` / `§44.3`); verifying this consistently with `Prop 44.3` / `Prop 47.1` across the full assembly remains open.

---

## 4. Scoped Tool Suggestion for Astra (`fvlt-fourier`)

Since `saphir` offered to have Astra build additional tools if needed, the single highest-value next diagnostic tool in `fvlt-fourier` would be a **local `p`-adic Witt-coset & Iwahori–Hecke Cartan-shift probe** (e.g., `padic_cartan_coset_probe`): given primes `p` (especially `p = 2` and odd ramified/split primes in `ℚ(i)` / `18480`), local Witt form, and Cartan exponents `e₁ ≥ ⋯ ≥ e_r`, compute exact local `p`-adic orbital-integral weights, Iwahori congruence volumes, and unipotent Cartan shift defects `e_a - e_b` across finite truncated shells. That would stress-test Liu's non-split and `p = 2` local normalization constants empirically before investing in full `p`-adic measure formalization in Lean.
