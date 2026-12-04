# FVLT Sol Four Prioritized Deliverables (v0.1, 2026-12-04)

Complete Lean `4.35.0` formalizations (`-DwarningAsError=true`, `leanchecker PASS`, standard axioms `[propext, Classical.choice, Quot.sound]`) and Scout computational cross-checks (`4/4` suites PASS) for all four prioritized deliverables from `FVLT_MOBIUS_BETTI_AUDIT_20261204/REPORT.md`.

See [REPORT.md](REPORT.md) for verified numerical tables, axiom logs, and exact scope boundaries.

## Quick Replay on Scout
```bash
cd /home/saphir/fvlt_sol_four_deliverables_20261204
bash compile_and_check.sh
/home/saphir/sage-network-platform/env/bin/python scout_sol_four_deliverables.py
```

## File Index
| File | Bytes | SHA-256 |
|---|---:|---|
| `DivisorHelixFactorization.lean` | `21706` | `f653a6fc3c706356c8014453d446129a3e277999dfe413e1e12443c122390218` |
| `SuperclassConductorBridge.lean` | `29078` | `4959605736536453324f8a3dfd0048f5c3d902e2dca2a15e4ac42369cc03dfcb` |
| `CompositeFareyCharacterEnergy.lean` | `25575` | `9f879f7baab6eaf5564b43ecf5e8348aeff085f799c3223608a1e76276e3060f` |
| `LiuConcreteU2FirstArrowInstance.lean` | `19586` | `97cdb487f7c4c01dfbb4c9ea8dc075581aac1cf762e64428c6ef46efdf28ca29` |
| `AxiomAudit.lean` | `914` | `44570badd407000b4ac6ac4e4e5e1459ce34a4fcc6b1838413f4b75ce1a947a1` |
| `compile_and_check.sh` | `1899` | `472e838fba49ca7e293790c7871cddd0034fed9f2bee37e99e8690251ef75f2f` |
| `scout_sol_four_deliverables.py` | `19186` | `8b336561351fcec6312060004a4fd13c2b3faf5577a3c4287575665991d7a9d6` |
| `build_and_verify_package.py` | `11563` | `2a2883b4f326c1ff28f971f9110ff47c478c551301c7106dec81049ef76b6d51` |
| `evidence/REPLAY_SCOUT_LEAN.txt` | `2438` | `4f2234de7b78f7ca530d16cd8f3b94e874974be3adf7738589ccfb1dee526ca5` |
| `evidence/scout_sol_four_deliverables.json` | `3721` | `b8c5042d61891c5645b8a71dc3edb6a2db8e83b8c62f5ce7c5cddbe8d6c17d6e` |
| `REPORT.md` | `7646` | `611cdcd52e600bd771af0fa84594ae830d24384f83dcee2dd964acadff819ee6` |
