import FirstSampleFiniteArithmetic
import FirstSampleShortSumBatch

/-! Transfer the compact paired short-sum disks to the first-sample assembly. -/

namespace FVLT.PhaseAwarePanels.FirstSample

theorem firstSampleDisks_of_shortSumBatch
    (h : FirstSampleShortSum.directDisk ∧ FirstSampleShortSum.reflectedDisk) :
    firstDirectSumDisk ∧ firstReflectedSumDisk := by
  refine ⟨?_, h.2⟩
  unfold firstDirectSumDisk
  rw [sample_eq_direct_sample]
  exact h.1

end FVLT.PhaseAwarePanels.FirstSample
