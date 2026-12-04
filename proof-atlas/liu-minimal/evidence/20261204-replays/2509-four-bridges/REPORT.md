# Sol Four Prioritized Deliverables — Lean 4.35.0 & Scout Verification Report

Generated mechanically from verified Scout Lean replay (`evidence/REPLAY_SCOUT_LEAN.txt`) and Scout Python suite (`evidence/scout_sol_four_deliverables.json`).
Additive-only build prepared by Gemini (`vision` seat) for `saphir` and `discipline`.

## Standing & Scope Discipline
- All 4 Lean modules compiled cleanly on `saphir@scout.local` under Lean `4.35.0` with `-DwarningAsError=true`.
- All 4 `.olean` artifacts replayed cleanly via `leanchecker` (`4/4` PASS).
- All `13` declarations audited in `AxiomAudit.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero RH/GRH assumptions).
- **Scope boundaries preserved:**
  - Deliverable 1 proves §9.7x factorization alignment, weighted height vs $\Omega$, single-prime Hasse cover displacement, and constant-profile zero apex defect (`30` vs `900`) — geometric closure alone cannot label $\mu$.
  - Deliverable 4 instantiates `LiuFirstArrowGramClosure.end_to_end_first_arrow_coercivity` on the concrete rank-2 `U(2)` / `D = 11` even Hermitian lattice model and proves its matrix-to-Gram identity from entries; **Liu's global infinite-dimensional `U(m, m)/U(n)` automorphic first-arrow estimate remains open**.
  - Composite Farey Parseval and `gcd`-sector lifting formalize the exact structural decomposition before squaring; **analytic RH bounds ($O_\delta(X^{1+\delta})$ / $N^{2+\varepsilon}$) remain open**.

## 1. Deliverable 1 — §9.7x Divisor Helix Factorization Bridge (`DivisorHelixFactorization.lean`)
- **Formalized declarations:** `P97_z_eq_weightedHeight`, `omegaOnAxes_eq_finset_sum_N`, `omegaOnAxes_eq_primeFactors_sum`, `hasse_cover_step`, `horizontalApex_eq_zero_of_const_exp`, `closure_cannot_label_moebius_30_900`.
- **Computational checks (`6` atoms, `107` divisors, `198` Hasse covers):**
  - `max_height_err = 0.000e+00`
  - `max_omega_err = 0`
  - `max_hasse_disp_err = 2.289e-16`
  - `N = 30`: `apex_radius = 3.331e-16`, `apex_defect_sq = 1.109e-31`, `moebius = -1`
  - `N = 900`: `apex_radius = 2.158e-16`, `apex_defect_sq = 4.656e-32`, `moebius = 0`
  - `N = 720`: `apex_radius = 0.944765`, `apex_defect_sq = 0.892582`, `moebius = 0` (matches kernel §9.7b `||A(720)||^2 = 0.892582`)

## 2. Deliverable 2 — II.3c Superclass & Exact-Conductor Bridge (`SuperclassConductorBridge.lean`)
- **Formalized declarations:** `superclassProj_unit_invariant`, `superclassProj_idempotent`, `superclassProj_chiMode`, `superclassProj_ramanujanSum`, `superclassProj_image_Hq` (`Submodule.map (superclassProjLM N) (H_q hqN) = Submodule.span ℂ {ramanujanSum hqN}`), `innerN_chiMode_eq`, `finrank_H_q`, `innerN_ramanujanSum`, `phase_loss_dimension` (`∑ q ∈ N.divisors, (q.totient - 1) = N - N.divisors.card`).
- **Computational checks (`N ∈ 1..120` and `720`, spectral matrices on `[12, 24, 30, 36, 40, 60]`):**
  - `max_phase_loss_err = 0` (`N=720`: `tau = 30`, `phase_loss = 690`, `N - tau = 690`)
  - `max_idem_err = 5.551e-17`
  - `max_proj_err = 1.121e-13`
  - `max_ortho_err = 1.793e-12`

## 3. Deliverable 3 — Composite Farey Denominator (`CompositeFareyCharacterEnergy.lean`)
- **Formalized declarations:** `composite_ortho`, `composite_inversion`, `composite_parseval` (for arbitrary `[NeZero q]`), `sector_interference_two`, `charCoeff_changeLevel_lift`, `moebius_eq_mu40`, `sol_N40_q8_chi4_fixture`, `sol_N40_fareyDiscrepancy_bridge`.
- **Computational checks (`14` `(N, q)` composite cases, `q ∈ {4, 6, 8, 9, 10, 12, 15}`, `N ∈ {40, 60}`):**
  - `max_parseval_err = 2.220e-16`
  - `max_lift_err = 6.804e-16`
  - Sol `N = 40, q = 8, χ_4` exact rational fixture:
    - `D40(1/8..7/8) = {'1': '-5/4', '3': '1/4', '5': '-1/4', '7': '5/4'}`
    - `by_gcd = {'1': '1/4', '2': '-1', '4': '0', '8': '0'}`
    - `grouped_coeff = -3/4`, `grouped_sq = 9/16` vs `ungrouped_sq = 17/16` (`interference_2Re = -1/2`)
    - `chi8_coeff = -1/2`, `chi8_sq = 1/4`, `parseval_avg_sq = 13/16` (`9/16 + 1/4 = 13/16`)

## 4. Deliverable 4 — Liu Concrete Rank-2 U(2) First-Arrow Instance (`LiuConcreteU2FirstArrowInstance.lean`)
- **Formalized declarations:** `H_sym_spectral_action`, `norm_T_pert_le`, `u2MoveSystem`, `u2_exact_gram_identity`, `u2_first_arrow_closure_instance` (instantiating `LiuFirstArrowGramClosure.end_to_end_first_arrow_coercivity`).
- **Computational checks (`D = 11` even Hermitian rank-2 `U(2)` model):**
  - `symmetrization_err = 8.882e-16`, `eigenpair_err = 2.220e-16`
  - `U_sq_minus_I_eq_T_pert_err = 6.939e-17`, `op_norm_T_pert = 0.210000 <= 0.25 = eta < 1/3`
  - `max_gram_err = 7.105e-15` (`54` test vectors), `min_coercivity_ratio = 1.033611 > 0.5` (exact minimum `3721/3600 = 1.033611`)

## 5. Axiom Audit & `leanchecker` Verification
```text
'FVLT.DivisorHelix.P97_z_eq_weightedHeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.DivisorHelix.hasse_cover_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.DivisorHelix.closure_cannot_label_moebius_30_900' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.SuperclassConductor.superclassProj_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.SuperclassConductor.superclassProj_image_Hq' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.SuperclassConductor.innerN_ramanujanSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.SuperclassConductor.phase_loss_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.CompositeFarey.composite_parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.CompositeFarey.charCoeff_changeLevel_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.CompositeFarey.sector_interference_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.CompositeFarey.sol_N40_q8_chi4_fixture' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.LiuConcreteU2.u2_exact_gram_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.LiuConcreteU2.u2_first_arrow_closure_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
leanchecker PASS DivisorHelixFactorization
leanchecker PASS SuperclassConductorBridge
leanchecker PASS CompositeFareyCharacterEnergy
leanchecker PASS LiuConcreteU2FirstArrowInstance
```

## 6. Artifact Manifest
### Lean Modules
| File | Bytes | SHA-256 |
|---|---:|---|
| `DivisorHelixFactorization.lean` | `21706` | `f653a6fc3c706356c8014453d446129a3e277999dfe413e1e12443c122390218` |
| `SuperclassConductorBridge.lean` | `29078` | `4959605736536453324f8a3dfd0048f5c3d902e2dca2a15e4ac42369cc03dfcb` |
| `CompositeFareyCharacterEnergy.lean` | `25575` | `9f879f7baab6eaf5564b43ecf5e8348aeff085f799c3223608a1e76276e3060f` |
| `LiuConcreteU2FirstArrowInstance.lean` | `19586` | `97cdb487f7c4c01dfbb4c9ea8dc075581aac1cf762e64428c6ef46efdf28ca29` |
| `AxiomAudit.lean` | `914` | `44570badd407000b4ac6ac4e4e5e1459ce34a4fcc6b1838413f4b75ce1a947a1` |

### Scripts & Evidence
| File | Bytes | SHA-256 |
|---|---:|---|
| `compile_and_check.sh` | `1899` | `472e838fba49ca7e293790c7871cddd0034fed9f2bee37e99e8690251ef75f2f` |
| `scout_sol_four_deliverables.py` | `19186` | `8b336561351fcec6312060004a4fd13c2b3faf5577a3c4287575665991d7a9d6` |
| `build_and_verify_package.py` | `11563` | `2a2883b4f326c1ff28f971f9110ff47c478c551301c7106dec81049ef76b6d51` |
| `evidence/REPLAY_SCOUT_LEAN.txt` | `2438` | `4f2234de7b78f7ca530d16cd8f3b94e874974be3adf7738589ccfb1dee526ca5` |
| `evidence/scout_sol_four_deliverables.json` | `3721` | `b8c5042d61891c5645b8a71dc3edb6a2db8e83b8c62f5ce7c5cddbe8d6c17d6e` |
