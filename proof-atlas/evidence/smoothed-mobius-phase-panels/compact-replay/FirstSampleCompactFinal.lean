module
public import FirstSampleCompactCompose
import AuditShortSum000001To691009

public theorem firstSampleBox_certified :
    FVLT.PhaseAwarePanels.FirstPanel.firstSampleBox :=
  FVLT.PhaseAwarePanels.FirstSample.firstSampleBox_of_compact_short_sums firstSamplePairedShortSumDisks
#print axioms firstSampleBox_certified
