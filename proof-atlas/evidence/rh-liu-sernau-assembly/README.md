# RH Liu–Sernau & Square-Root Cancellation Standalone Lean 4.35.0 Assembly

Separate Lean 4.35.0 compilation and verification workbench built for `saphir` so that patching **either**:
1. **Route A:** Baiying Liu (`arXiv:2611.38136v1`, 27 Nov 2026) / Sernau `[65]` / Alpöge `[3]` 6-part spine (`LiuSpineHoles.lean` + `PartVIClosure.lean`), **or**
2. **Routes B1–B6:** Any of the streamlined square-root cancellation / FVLT / Farey criteria (`SquareRootCancellationRoutes.lean`),

compiles directly into Mathlib's `RiemannHypothesis` via `RHAssembly.riemannHypothesis_of_patch` (`MainAssembly.lean` / `PatchWorkspace.lean`), while keeping the Proof Atlas (`hypatiaa/arithmetic-fourier-rh`) and FVLT Kernel Atlas (`hypatiaa/FVLT`) completely intact.

## Credits
- **Baiying Liu** (Purdue University, `arXiv:2611.38136v1`, 27 Nov 2026), **Sernau** (`[65]`), and **Alpöge** (`[3]`) for the automorphic theta-lift / product-formula / one-sided Mellin reduction architecture.
- **`saphir`** (Ratioque / FVLT project lead), **Astra**, **Opus**, and **Vision** for the arithmetic-Fourier equivalences, crystal-bridge formalization, prime-switch finite Hurst transfer, and Lean 4.35.0 assembly workbench.

## Files in This Folder

| File | Bytes | SHA-256 | Role |
|---|---:|---|---|
| `LiuSpineHoles.lean` | 8545 | `e908478853af2cf701886519c0707ad54d3a26652fadb6796cb93b319d4eab14` | Typed `PartII_to_V_IntegerScaleInput`, `PartVI_CutoffAndBoxClosure`, and conditional proof `riemannHypothesis_of_liu_spine` |
| `SquareRootCancellationRoutes.lean` | 5701 | `88fd622747a992b8c776e042a8b3d1cf23b416a5f450fa0a6de2c8d02be325b8` | 6 direct square-root cancellation routes B1–B6 to `RiemannHypothesis` + finite-range `FiniteHurstTransfer` exports |
| `MainAssembly.lean` | 3166 | `4d4b6ac9ea0040ee84c8ee1429781a2474c7ca1ca7a3fe7a3f475cac036dbdc3` | Unified `RHClosurePatch` union + `riemannHypothesis_of_patch` & `riemannHypothesis_iff_patch` |
| `PatchWorkspace.lean` | 1203 | `8ab398ea888662b38bb1b7cbefdcd59097258131fa03ed7cd2e6a04d6621f132` | Drop-in active slot `rh_from_active_patch` for closing any patch |
| `PartVIClosure.lean` | 24407 | `b52289b051eea216cc7f8363aab9b80a30cb0f0637610153f6372b1f9d2b98eb` | Closes 6 concrete sub-holes from §§5, 45, 46, 47 (`ReducedLiuCoreHoles → RiemannHypothesis`) |
| `EllipticPrimeRoles.lean` | 14264 | `2cefba572ae88290d7725d17462a0486e88dd8ac68ab8ef37ff493c78cdc09c8` | Formalizes Group D curve `37a1` (`WeierstrassCurve ℤ`), Hasse traces `p = 2..37`, frame nesting (`6 ∣ 18480`, `18480 ∣ 8·30030`), and `legendreSym` twist bridge |
| `replay.py` | 5596 | `78c395533af76f6ce383d42189c03e452edb5ceff7f98987ce68661a048b485b` | Clean-room Lean 4.35.0 compiler, `-DwarningAsError=true` enforcer, `#print axioms` auditor, and `LeanChecker` replay driver |
| `REPLAY.txt` | 6353 | `9f195240fa4adaff31600d467dcf2a00a2c337c3ea12325ec9a0220e22d3df6e` | Recorded Lean 4.35.0 build log: `Axiom audit PASS 38` and `Kernel replay PASS` on all 6 assembly modules |
| `HOLE_LEDGER.md` | — | see `SHA256SUMS.txt` | Detailed ledger of omitted Alpöge-v1 branches, 38 proved links, Sage scale audit, `37a1` prime roles, and remaining patch holes |

## How to Run Verification

```bash
python replay.py
```

`replay.py` verifies:
1. Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679` and `Verified.olean` (`34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`),
2. Clean compilation of all 7 pinned dependencies + all 6 assembly modules with `-DwarningAsError=true`,
3. `#print axioms` across all `38` assembly theorems (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorryAx`, zero custom axioms),
4. `LeanChecker` `replayFromImports` kernel replay on `LiuSpineHoles`, `SquareRootCancellationRoutes`, `MainAssembly`, `PatchWorkspace`, `PartVIClosure`, and `EllipticPrimeRoles`.
