import Bounds37
namespace FVLT.Curve37
open scoped NNReal
noncomputable section
def low := roots.1.choose
def mid := roots.2.1.choose
def high := roots.2.2.choose
def gap (x : ℝ) : ℝ≥0 := ⟨Real.sqrt (high-x), Real.sqrt_nonneg _⟩
def mean := NNReal.agm (gap low) (gap mid)
def omega37 := 2*Real.pi / (mean:ℝ)

theorem rootSpec : cubic low = 0 ∧ cubic mid = 0 ∧ cubic high = 0 ∧ low < mid ∧ mid < high := by
  have l : low ∈ Set.Ioo (-(6:ℝ)/5) (-1) := roots.1.choose_spec.1
  have m : mid ∈ Set.Ioo ((1:ℝ)/5) (3/10) := roots.2.1.choose_spec.1
  have h : high ∈ Set.Ioo ((4:ℝ)/5) (9/10) := roots.2.2.choose_spec.1
  exact ⟨roots.1.choose_spec.2,roots.2.1.choose_spec.2,roots.2.2.choose_spec.2,
    by linarith [l.2,m.1], by linarith [m.2,h.1]⟩

theorem periodBound : 4 < omega37 := by
  have lm := rootSpec.2.2.2.1
  have mh := rootSpec.2.2.2.2
  have p (t : ℝ) (ht : t < high) : 0 < gap t :=
    show (0:ℝ)<Real.sqrt (high-t) from Real.sqrt_pos.mpr (sub_pos.mpr ht)
  have pos : 0 < mean := NNReal.agm_pos (p low (lm.trans mh)) (p mid mh)
  have cmp : gap mid ≤ gap low := show Real.sqrt (high-mid) ≤ Real.sqrt (high-low) from
    Real.sqrt_le_sqrt (by linarith)
  have ub : mean ≤ gap low := NNReal.agm_le_max.trans (max_le le_rfl cmp)
  exact period (a:=high) (c:=low) (M:=(mean:ℝ)) roots.1.choose_spec.1.1
    roots.2.2.choose_spec.1.2 pos ub

#print axioms periodBound
end
end FVLT.Curve37
