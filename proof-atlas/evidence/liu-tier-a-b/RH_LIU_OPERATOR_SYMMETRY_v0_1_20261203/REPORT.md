# Operator Symmetry Invariances & Obstructions (`RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203`)

Prepared by `vision` (Antigravity / Gemini) for `saphir` (`2026-12-03`), utilizing Astra's `fvlt-fourier v0.8.0` tool `operator_symmetry` deployed on `nucleus`.  
Additive package built atop pinned `Mathlib` (`56a005855ea17e0b0958f73ec801ae140b0a1679`), `Lean 4.35.0`, `Verified.olean` (`34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`), `RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202`, `LIU_PROP5_1_SPAN_20261202/LiuSpan.lean`, `RH_LIU_PROP5_1_PROP22_1_BRIDGE_v0_1_20261202`, `RH_LIU_PARTS_II_V_DEEP_CORE_v0_1_20261203`, and `RH_LIU_PADIC_CARTAN_PROBE_v0_1_20261203`.  
Zero RH or GRH assumptions. Zero `sorry`s. Zero Wolfram calls. Prior releases untouched (`v0_5` `19/19`, `Prop5_1_Prop22_1` `6/6`, `DeepCore` `9/9`, `PadicCartan` `9/9`, `0` errors).

---

## 1. Kernel-Verified Lean 4.35.0 Module (`-DwarningAsError=true`)

[LiuOperatorSymmetry.lean](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/LiuOperatorSymmetry.lean) (`7,666` B, `161` lines, `15` declarations, SHA-256 `676faaf14da4ae1f6bbfd2ca35cc1bd47ea242a639d6f23de4c3bfec42c08007`) compiled cleanly from source via [replay.py](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/replay.py) (`9,722` B, `a1ee530677367aba5a7e39f5d1dddbf2a59f277046b25f82089239df8ec2dfce`) $\to$ [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/REPLAY.txt) (`6,816` B, `6dd7278efbe0aff33a31da935a6f371ed2811d17806614b11dad2fdd15c9afa2`):
- **Axiom audit:** `Axiom audit PASS 15` (`[propext, Classical.choice, Quot.sound]` only).
- **Kernel replay:** `Kernel replay PASS` across all `22` modules (`14` `v0_5` + `LiuSpan` + `2` bridge + `3` deep + `LiuPadicCartanLocal` + `LiuOperatorSymmetry`).
- **Source concordance:** [verify_release.py](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/verify_release.py) confirmed `30/30` SHA-256 concordance checks against [REPLAY.txt](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/REPLAY.txt) with `0` mismatches.

### Proved Declarations (`RHAssembly.OperatorSymmetry`)
- Definitions: `fullEnergy`, `lineEnergy`, `mirrorZ`.
- Sector domination: `fullEnergy_nonneg`, `lineEnergy_nonneg`, `lineEnergy_le_fullEnergy` (`lineEnergy S z ≤ fullEnergy S z` on any nonempty finite mode sector `S`).
- Exact operator symmetries:
  - `mirror_preserves_fullEnergy` & `mirror_preserves_lineEnergy` (`z ↦ -(starRingEnd ℂ z)`).
  - `scale_fullEnergy_eq` & `scale_lineEnergy_eq` (real scalar `c` scales both by exact `c^2`).
  - `unit_perm_preserves_fullEnergy` & `unit_perm_preserves_lineEnergy` (sector-preserving permutations `σ : Equiv.Perm ι` modeling `u ∈ (ℤ/Nℤ)ˣ` mode pushforward).
  - `phase_twist_preserves_fullEnergy` (unit-modulus mode twists `‖u j‖ = 1`, modeling circular shifts).
- Finite symmetry-breaking witnesses (`N = 4`):
  - `shift_breaks_lineEnergy_witness` (matching `n4_shift1`: `(1, -1) ↦ (i, i)` keeps `fullEnergy = 2` while moving `lineEnergy` from `0` to `2`).
  - `tilt_breaks_dc_energy_witness` (matching `n4_dc_tilt1`: DC `[2, 2, 2, 2]` tilted by `t ↦ t` moves total mean square from `4` to `30`).

---

## 2. Empirical `fvlt-fourier v0.8.0` (`operator_symmetry`) Probe Findings

First verified Astra's own `v0.8.0` unit tests on `nucleus` (`operator_symmetry_tests.py`, `walk_symmetry_tests.py`: `13` tests `OK` in `0.240s`).  
Then executed [run_operator_symmetry_probes.py](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/run_operator_symmetry_probes.py) (`6,149` B) $\to$ [evidence/operator_symmetry_probes.json](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/evidence/operator_symmetry_probes.json) (`129,543` B, `7,847` lines, SHA-256 `15ea8c878c3e22ad4faf2b34b74b71e27b8bbfadc188d502249b3b541fdf19c7`) and checked all exact rational Parseval/symmetry invariants via [summarize_probes.py](file:///c:/Users/robin/s6_atom/RH_LIU_OPERATOR_SYMMETRY_v0_1_20261203/summarize_probes.py) (`3,725` B):

1. **Exact Gaussian-rational `signal` probes (`26` calls across `N ∈ {4, 12, 60, 720, 2310}`):**
   - Exact Parseval identity `∑_{q | N} full(q) = (1/N) ∑ |x(t)|^2` and `0 ≤ line(q) ≤ full(q)` verified to exact `Fraction` equality before and after every operator across all divisor lattices (up to all `32` divisors of `2310 = 2 * 3 * 5 * 7 * 11`, the squarefree core of Liu's `18480`).
   - `mirror` (`z ↦ [-re, im]`) and `unit` (`u ∈ (ℤ/Nℤ)ˣ` pushforward: `u=3` at `N=4`, `u=5` at `N=12`, `u=7` at `N=60, 720`, `u=13` at `N=720, 2310`, `u=17` at `N=2310`): `before == after` on every divisor (`max_line_diff = 0`).
   - `scale` (`c_B = 5/363` from `Prop 7.10` and `-3/2`): every `full(q)` and `line(q)` scales by exact `c^2` (`25/131769` for `5/363`, e.g., `N=4`: `2 -> 50/131769`, `N=2310`: `146/77 -> 3650/10146213`).
   - `shift`: preserves every `full(q)` identically while breaking `line(q)` (`max_line_diff = 2` at `N=4`, `1177/75` at `N=12`, `2/75` at `N=60`, `833/28800` at `N=720`, `2592/5929` at `N=2310`).
   - `tilt`: breaks Parseval mean square (`4 -> 30` at `N=4`, `130478/675 -> 5837221/270` at `N=12`, `2303/720 -> 25006951/45` at `N=720`, `146/77 -> 50705117/15` at `N=2310`), while inverse `tilt=-1` restores exact DC `[2,2,2,2]` energy `30 -> 4`.
2. **Walk Explorer `walk` replay probes (`13` calls across `N ∈ {720, 2310}`):**
   - Verified `0 ≤ line ≤ full` on all `13` runs. Chirality `n6 = 1` vs `-1` (`walk_720_complete_pos/neg` `(full=1.484, line=0.0014815)`, `walk_2310_q210_complete_pos/neg` `(full=24.2879, line=0.0231859)`) preserves both energy readouts.
   - Offset complete-period runs (`N=720, phi1=-24, steps=696` and `phi3=352, steps=368`) cancel to `0`, whereas finite-window cuts (`steps=200`) and non-zero `tilt` (`0.5, -0.5, 1.0`) inject large window/tilt energy (`4.92372 -> 421.65` at `tilt=0.5`, `47564` at `tilt=1.0`, `0.137814` at `tilt=-0.5`).
