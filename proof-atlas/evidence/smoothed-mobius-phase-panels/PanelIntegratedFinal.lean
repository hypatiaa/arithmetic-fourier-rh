module

public import PanelIntegratedGate
import PanelSharedMomentDisks

/-! The complete first phase panel from one shared short-sum certificate and one
shared contour-grid certificate. -/

@[expose] public section

namespace FVLT.PhaseAwarePanels.FirstPanel.PanelBatch

/-- Lean certificates for the actual 36 values on the first sampling circle. -/
theorem everySampleDisk_certified (j : Fin 36) :
    ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (1/10^10 : ℝ) :=
  every_sample_disk_of_moments panelSharedMomentDisks j

/-- The original first panel has no zeta zero and has the certified reciprocal bound. -/
theorem firstPhasePanel_certified {s : ℂ} (hs : inPanel s) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (10000 / 5879 : ℝ) :=
  firstPanel_reciprocal_of_recorded_disks hs everySampleDisk_certified

#print axioms everySampleDisk_certified
#print axioms firstPhasePanel_certified

end FVLT.PhaseAwarePanels.FirstPanel.PanelBatch
