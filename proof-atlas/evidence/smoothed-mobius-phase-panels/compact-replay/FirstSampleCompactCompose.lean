module
public import FirstSampleShortSumAssembly
public import FirstSampleTwoGridDisks

namespace FVLT.PhaseAwarePanels.FirstSample
public theorem firstSampleBox_of_compact_short_sums
    (h : FirstSampleShortSum.directDisk ∧ FirstSampleShortSum.reflectedDisk) :
    FirstPanel.firstSampleBox :=
  let disks := firstSampleDisks_of_shortSumBatch h
  firstSampleBox_of_shortSumDisks disks.1 disks.2
end FVLT.PhaseAwarePanels.FirstSample
