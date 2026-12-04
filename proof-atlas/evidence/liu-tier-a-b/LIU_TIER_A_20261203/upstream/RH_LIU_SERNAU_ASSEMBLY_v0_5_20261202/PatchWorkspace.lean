import MainAssembly

/-!
# Active Patch Slot (`PatchWorkspace`)

Drop a finished Lean proof of ANY constructor of `RHAssembly.RHClosurePatch` here
(or import a completed patch module and pass it to `rh_from_active_patch`),
then run `python replay.py` to compile end-to-end to Mathlib's `RiemannHypothesis`
under `-DwarningAsError=true`, `#print axioms`, and `LeanChecker` kernel replay.

See `HOLE_LEDGER.md` for exact status of:
  - Route A (`RHClosurePatch.liuSpine`): Baiying Liu (`arXiv:2611.38136v1`) / Sernau `[65]`
  - Routes B1–B6 (`oneSidedRiesz`, `oneSidedDyadic`, `oneSidedFourierScalar`,
    `coherentEnergy`, `crystalSlabV`, `fareyFirstHarmonic`): direct square-root
    cancellation criteria.

Attribution:
- Workspace prepared for `saphir` (Ratioque / FVLT assembly bench).
-/

noncomputable section

namespace RHAssembly.PatchSlot

/-- Active closure endpoint: replace `p` in your downstream patch theorem with
a constructed `RHAssembly.RHClosurePatch` term to obtain an unconditional
kernel-checked proof of `RiemannHypothesis`. -/
theorem rh_from_active_patch (p : RHAssembly.RHClosurePatch) : RiemannHypothesis :=
  RHAssembly.riemannHypothesis_of_patch p

end RHAssembly.PatchSlot
