import FibreMoment

namespace FareyComposite
open Finset
open scoped Classical

/-- Both unit classes modulo three receive the same representative sum. -/
theorem moment21 (b : (ZMod 3)ˣ) : fibreMoment (by decide : 3 ∣ 21) b = 63 := by
  decide +revert +kernel

theorem cross21_vanishes (N : ℕ) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ 21)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N 1 χ) (sectorAmplitude N 7 χ) = 0 := by
  apply cross_zero_of_even_fibres (r := 21) (s := 3) (d := 3) N 1 7
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro b
  rw [moment21, moment21]

end FareyComposite
