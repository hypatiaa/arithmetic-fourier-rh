import FirstSampleDirectGrid
import FirstSampleReflectedGrid

/-! Close both quadrature-grid inputs of the original first-sample statement. -/

namespace FVLT.PhaseAwarePanels.FirstSample

open FirstPanel

theorem firstSampleBothGridDisks : firstDirectGridDisk ∧ firstReflectedGridDisk :=
  ⟨Grid.direct.certifiedGridDisk, Grid.reflected.certifiedGridDisk⟩

theorem firstSampleBox_of_shortSumDisks
    (direct : firstDirectSumDisk) (reflected : firstReflectedSumDisk) : firstSampleBox :=
  firstSampleBox_of_four_disks direct reflected firstSampleBothGridDisks.1 firstSampleBothGridDisks.2

end FVLT.PhaseAwarePanels.FirstSample
