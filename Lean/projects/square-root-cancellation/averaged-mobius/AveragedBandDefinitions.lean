import QuotientInterior
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MobiusBand

open Finset

/-- The actual signed Möbius band, with strict lower endpoint. -/
noncomputable def V (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc ⌊x / 2⌋₊ ⌊x⌋₊, (QuotientInterior.c n : ℝ)

/-- The dyadic average of the band, normalized by interval length. -/
noncomputable def U (x : ℝ) : ℝ :=
  (∫ t in x..2*x, V t) / x

end MobiusBand
