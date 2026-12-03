# RH Liu Tier B Mechanisms & Local-Model Release (`v0.1`, 2026-12-03)

**Release Directory:** `RH_LIU_TIER_B_MECHANISMS_v0_1_20261203/`  
**Authorization & Attribution:** Authorized by `saphir`; `fvlt-fourier v0.10.2` (`GramPairing`, `SplitIwahori`, `GarciaPhaseTorus`, `DualFock`) built by Astra on `nucleus` (`/home/saphir/fourier-nucleus/current -> /home/saphir/fvlt_fourier_mcp_v0_10_2_20261203`); Sol (`discipline`) authored `LiuCompletionSupport.lean` and `LiuClearingMatrix.lean` in `LIU_PARTS_II_V_MEMBRANE_20261203/`; Vision (`vision`) authored `LiuTierBMechanisms.lean`, ran the `30`-probe `v0.10.2` campaign and `26`-module Lean `4.35.0` replay, and packaged verification.  
**Epistemic Standing:** Zero `RH`/`GRH` assumptions, zero `sorry`, `-DwarningAsError=true`, zero Wolfram calls. Both the `6` Lean theorems and the `30` exact finite probes reduce and stress-test mechanisms **inside** Tier B items (1)–(3); they do **not** establish unconditional existence of Liu's global automorphic datum or universal eventual prime-progression remainders (`PartsIItoVAsymptoticObligation 18480 9239` remains open).

---

## 1. Check Summary & Provenance

| Check / Gate | Command / Target | Observed Result |
|---|---|---|
| `fvlt-fourier v0.10.2` unit tests (`nucleus`) | `/home/saphir/sage-network-platform/env/bin/python -m unittest gram_pairing_tests.py split_iwahori_tests.py dual_fock_tests.py garcia_torus_tests.py -v` | `24` tests `OK` in `0.699s` |
| `Tier B` probe campaign (`nucleus`) | `run_tier_b_probes.py` -> `evidence/tier_b_probes.json` | `30` exact probes (`b109532a476267ae1e7e93c541e3d86dcd5f98e034fcab464fd308ff82e4715f`, `82,600` B, `4,319` lines) |
| Lean source replay (`nucleus`) | `replay.py` (`task-18463`, exit `0`) -> `REPLAY.txt` | `Axiom audit PASS 6` (standard axioms only); `Kernel replay PASS` (`26` modules); SHA-256 `4be8239491ef2965e0c34253bdf1e8f52b3b40881c9551e205b74417ddd539b1` |
| Local manifest & concordance | `verify_release.py` | Exit `0`; `REPLAY_CONCORDANCE: checked=34, mismatches=0`; `REPLAY_GATES: kernel_passes=26, axiom_audit=['6']` |
| Immutable upstream packages | `verify_release.py` across all `7` prior manifests | `v0_5` (`19`), `bridge` (`6`), `deep_core` (`9`), `padic_cartan` (`9`), `operator_symmetry` (`9`), `scale_budget_audit` (`9`), `membrane` (`7`) — `0` errors across all `7` |

### Pinned Release Files (`RH_LIU_TIER_B_MECHANISMS_v0_1_20261203/`)
- `LiuTierBMechanisms.lean`: `15,058` B, `312` lines, SHA-256 `4dd75b5ae098eded7fdebcdf0c9f97c853b5144dbb9a226cfbd7ad5f687c005b`
- `evidence/tier_b_probes.json`: `82,600` B, `4,319` lines, SHA-256 `b109532a476267ae1e7e93c541e3d86dcd5f98e034fcab464fd308ff82e4715f`
- `replay.py`: `9,773` B, `234` lines, SHA-256 `45d7b51844c5a84b9bc75eb0a8976936346cdce949432df8d9718b71e6ff811f`
- `REPLAY.txt`: `6,630` B, `70` lines, SHA-256 `4be8239491ef2965e0c34253bdf1e8f52b3b40881c9551e205b74417ddd539b1`
- `run_tier_b_probes.py`: `6,463` B, `145` lines, SHA-256 `ecf99e6dc58f379ac01cee3222ec051b103773b39b504873755a02872678e415`
- `summarize_probes.py`: `1,769` B, `43` lines, SHA-256 `5007a11d8f99a466446806057b9abe45da13fbe5c7a849dce5776bbd986fcd9a`
- `verify_release.py`: `3,792` B, `99` lines, SHA-256 `febb3906212de029af5dfce60c4ca89b4d88839db9ee8f9dbe3547c049115411`
- Exact post-write byte counts and SHA-256 digests for `REPORT.md`, `README.md`, and regenerated `SHA256SUMS.txt` are recorded in `SHA256SUMS.txt`.

---

## 2. Formal Reductions in `LiuTierBMechanisms.lean` (`26`-Module Replay)

Pinned toolchain: Lean `4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `Verified.olean` `34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`, compiling `-DwarningAsError=true` across `14` `v0_5` modules + `LiuSpan` + `2` bridge + `3` deep + `LiuPadicCartanLocal` + `LiuOperatorSymmetry` + `LiuScaleBudgetFeasibility` + Sol's `2` Membrane modules (`LiuCompletionSupport`, `LiuClearingMatrix`) + `LiuTierBMechanisms` (`26/26` `Kernel replay PASS`).

1. **`hecke_product_colength_bound`** (`[propext, Classical.choice, Quot.sound]`) — Formalizes `§20.3.3` (`liu_all.txt` pp. 243): length additivity across the Hecke product $Y_\Lambda$ gives normalized colength $\le d_X (14fa/p + 1/m) \le d_X (faB^2/p)$.
2. **`clear_submodule_via_ambient_smith`** (`[propext, Classical.choice, Quot.sound]`) — Connects `Prop 22.1` (`liu_all.txt` pp. 265) directly to Sol's `LiuCompletion.clear_finite_rows`, constructing an integral valuation-ring column matrix `C` with `C.det ≠ 0`, `C.det ∣ ∏ d_i`, every cleared column remaining inside the characteristic-zero kernel submodule `S`, and every ambient Smith coordinate divisible by `d_i`.
3. **`rt1_period_ratio_bounds`** (`[propext, Classical.choice, Quot.sound]`) — Formalizes `§38.3` `(RT1)` (`liu_all.txt` pp. 452–453): from the exact-support identity `d_z * vR = vFQ - vF0`, norm tests, `q_{w*} - 1 ∣ A_aut`, and integrality `0 ≤ vFQ`, derives both the lower bound `-vF0 / d_z ≤ vR` and the prime allowance `vR ≤ (4*f + 3) * r * vA + (1/2)^ℓ`.
4. **`first_arrow_injective_of_perturbation`** (`[propext, Classical.choice, Quot.sound]`) — Formalizes `§44.1` (`liu_all.txt` pp. 530): on complex inner product spaces, `‖V y - y‖ ≤ 1/2 * ‖y‖` implies injectivity of `V`, hence injectivity of `A` via `w₀ ⟪Ax, Ay⟫ = c ⟪x, Vy⟫` (`c ≠ 0`) and injectivity of `B` via `⟪x, By⟫ = ⟪Ax, Ay⟫`.
5. **`gc2_from_gc1_and_nonzero_u`** (`[propext, Classical.choice, Quot.sound]`) — Formalizes `§44.1` `(GC1) ⇒ (GC2)` without dividing by `u_{i,n}`, feeds `(GC2)` into Sol's `LiuCompletion.chain_zero_kernel_of_return` to deduce injectivity of every weighted chain `X_{i,n}`, and forces `u_{i,s} ≠ 0` whenever `V i 0` is nontrivial.
6. **`gram_pairing_separation_iff`** (`[propext]`) — Formalizes the exact `GramPairing` criterion: `∀ d ∈ S, (∀ p ∈ P, pairing p d = 0) → d = 0` holds iff `S ∩ ker(P) ⊆ {0}`, certifying `Y = F` whenever `Y - F ∈ S` and the pairing defect vanishes.

---

## 3. Exact `fvlt-fourier v0.10.2` Probe Results (`30` Probes via `summarize_probes.py`)

### A. `gram_pairing` (`7` probes — Tier B.3 / Witt & Indefinite Probe Separation)
- `witt_self_probe_invisible`: `is_isometry=True moves=True detects=False dir_sep=False dir_nullity=1 res_in_dir=True`
- `witt_opposite_probe_detects_in_direction`: `is_isometry=True moves=True detects=True dir_sep=True dir_nullity=0 res_in_dir=True`
- `witt_full_basis_probes`: `is_isometry=True moves=True detects=True dir_sep=True dir_nullity=0 res_in_dir=True`
- `rank4_split_hermitian_partial_glued`: `is_isometry=True moves=True detects=True dir_sep=False dir_nullity=1 res_in_dir=True`
- `rank4_split_hermitian_full_glued`: `is_isometry=True moves=True detects=True dir_sep=True dir_nullity=0 res_in_dir=True`
- `complex_hermitian_unipotent_shear`: `is_isometry=True moves=True detects=True dir_sep=True dir_nullity=0 res_in_dir=True`
- `degenerate_ambient_radical`: `is_isometry=None moves=True detects=False dir_sep=False dir_nullity=1 res_in_dir=True`

### B. `split_iwahori` (`5` probes — Tier B.1 / $GL_r(\mathbb{Q}_p)$ Upper-Flag Subgroup Volumes)
- `gl2_p2_exp2_0_d1`: `p=2 rank=2 depth=1 len=2 iwahori_vol=1/3 double_coset_rc=4 roots=2`
- `gl2_p3_exp4_0_d2`: `p=3 rank=2 depth=2 len=4 iwahori_vol=1/4 double_coset_rc=81 roots=2`
- `gl3_p5_exp3_1_0_d2`: `p=5 rank=3 depth=2 len=6 iwahori_vol=1/186 double_coset_rc=15625 roots=6`
- `gl3_p7_exp3_1_0_d1`: `p=7 rank=3 depth=1 len=6 iwahori_vol=1/456 double_coset_rc=117649 roots=6`
- `gl4_p11_exp4_2_0_0_d3`: `p=11 rank=4 depth=3 len=14 iwahori_vol=1/2336544 double_coset_rc=379749833583241 roots=12`

### C. `garcia_torus` (`14` probes — Prime Torus / `GENESIS` Collision Fibres)
- `torus_q7_g2_a1_b1`: `q=7 g=2 arrows=3 pairs=49 tuples=49 fibre=1 sum_zero=True terms=2`
- `torus_q7_g2_a1_b0_gaussian`: `q=7 g=2 arrows=3 pairs=49 tuples=49 fibre=1 sum_zero=True terms=3`
- `torus_q11_g3_a1_b1`: `q=11 g=3 arrows=5 pairs=121 tuples=121 fibre=1 sum_zero=True terms=3`
- `torus_q13_g2_a1_b1`: `q=13 g=2 arrows=12 pairs=169 tuples=169 fibre=1 sum_zero=True terms=7`
- `torus_q15_g2_a1_b1`: `q=15 g=2 arrows=4 pairs=225 tuples=75 fibre=3 sum_zero=True terms=3`
- `torus_q15_g4_a1_b1_fibre15`: `q=15 g=4 arrows=2 pairs=225 tuples=15 fibre=15 sum_zero=False terms=2`
- `torus_q17_g3_a1_b1`: `q=17 g=3 arrows=16 pairs=289 tuples=289 fibre=1 sum_zero=True terms=9`
- `torus_q19_g2_a1_b1`: `q=19 g=2 arrows=18 pairs=361 tuples=361 fibre=1 sum_zero=True terms=10`
- `torus_q23_g5_a1_b1`: `q=23 g=5 arrows=22 pairs=529 tuples=529 fibre=1 sum_zero=True terms=12`
- `torus_q29_g2_a1_b1`: `q=29 g=2 arrows=28 pairs=841 tuples=841 fibre=1 sum_zero=True terms=15`
- `torus_q31_g3_a1_b1`: `q=31 g=3 arrows=30 pairs=961 tuples=961 fibre=1 sum_zero=True terms=16`
- `torus_q35_g6_a1_b1_fibre35`: `q=35 g=6 arrows=2 pairs=1225 tuples=35 fibre=35 sum_zero=False terms=2`
- `torus_q35_g2_a1_b1`: `q=35 g=2 arrows=12 pairs=1225 tuples=1225 fibre=1 sum_zero=True terms=6`
- `torus_q61_g2_a1_b1`: `q=61 g=2 arrows=60 pairs=3721 tuples=3721 fibre=1 sum_zero=True terms=31`

### D. `dual_fock` (`4` probes — Coprime-Shell CRT Product vs. Additive Lifts)
- `crt_7_11`: `N=77 prod_E=1925/16 prod_topE=385/16 add_E=385/2 add_topE=0`
- `crt_15_16`: `N=240 prod_E=720 prod_topE=720 add_E=840 add_topE=0`
- `crt_30_1001_spine`: `N=30030 prod_E=120120 prod_topE=60060 add_E=120120 add_topE=0`
- `crt_720_1001_shell`: `N=720720 prod_E=720720 prod_topE=720720 add_E=1801800 add_topE=0`

---

## 4. What Remains Open in Tier B

1. **Common Local Gauge & Actual Unscaled Norm (`Prop 22.1` / `Prop 7.10`, `§§20.3–22.3`, `Lemmas 7.3, 7.5, Prop 7.8`):** Constructing the actual cuspform family $U_g(S) = P_g(S)$, verifying the local operator inclusions feeding `§20.3.3` and `Prop 21.1`, and proving the unscaled norm lower bound $b_p \ge \exp(x^\varepsilon)$.
2. **Actual `RT1` Norm Tests & Period-Coordinate Identity (`§§38.1, 38.4, 44.3`):** Instantiating `rt1_period_ratio_bounds` on Liu's actual automorphic period ratios, verifying the single path denominator and integral transport across class representatives, and bounding the `C9` completion cost.
3. **Automorphic First-Arrow Perturbation & `(GC1)` Inputs (`§§44.1, 41.1.6, Prop 39.1`):** Proving `‖V_i - I‖ ≤ 1/2`, the concrete first-arrow Gram identity, `(GC1)`, and single-lift injectivity on Liu's automorphic chain so `first_arrow_injective_of_perturbation` and `gc2_from_gc1_and_nonzero_u` fire unconditionally.
4. **Global Eventual Marked Petersson Datum & AP Remainders (`PartIItoVAsymptoticObligation 18480 9239`):** Instantiating items (1)–(3) universally for every $y \ge X_0$ together with the multiplicity floor and actual AP prime remainders for $d \equiv 9239 \pmod{18480}$.
