module

public import FirstSampleShortSumBatch
import FirstSampleShortSumFinalize
meta import FirstSampleShortSumFinalize
meta import FirstSampleShortSumBatch
import ShortSum000001To691009

open FVLT.PhaseAwarePanels.FirstSampleShortSum
set_option maxHeartbeats 0
set_option maxRecDepth 8192

public theorem firstSamplePairedShortSumDisks : directDisk ∧ reflectedDisk :=
  certifiedPairedShortSumDisks% paired1To691009
#print axioms firstSamplePairedShortSumDisks
