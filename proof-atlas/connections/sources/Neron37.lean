import Components37
import Projective37
namespace FVLT.Curve37
open MeasureTheory Real Set WeierstrassCurve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Absolute dx / F_y on the given minimal Weierstrass model, in the x chart.
    At a vertical tangent division by zero is totalized as zero. -/
def sheetMass (x y : ℝ) :=
  if (curve ℝ).toAffine.Equation x y then
    |((curve ℝ).toAffine.polynomialY.evalEval x y)⁻¹| else 0

def fibreMass (x : ℝ) := ∑ᶠ y : ℝ, sheetMass x y

/-- The full real period in x coordinates. Both signs of y are counted.
    The point at infinity lies off this affine chart. -/
def neronPeriod := ∫ x : ℝ, fibreMass x

theorem sheetFormula (x y : ℝ) :
    sheetMass x y = if (curve ℝ).toAffine.Equation x y then |nForm y| else 0 := by
  simp [sheetMass,Affine.evalEval_polynomialY,nForm,curve]

theorem exceptional {x y : ℝ} (h : (curve ℝ).toAffine.Equation x y)
    (v : (curve ℝ).toAffine.polynomialY.evalEval x y = 0) :
    (x=low ∨ x=mid ∨ x=high) ∧ y= -1/2 := by
  simp [Affine.evalEval_polynomialY,curve] at v
  rw [realLocus,v,cubicFactors] at h
  constructor
  · simpa [mul_eq_zero,sub_eq_zero,or_assoc] using h.symm
  · linarith

theorem mass_eq {x : ℝ} (h : 0 < cubic x) : fibreMass x = weight x := by
  have ch := (chart h).1
  let s : Finset ℝ := {branch x 1,branch x (-1)}
  have sub : Function.support (sheetMass x) ⊆ (s : Set ℝ) := by
    intro y hy
    have he : (curve ℝ).toAffine.Equation x y := by
      by_contra z
      exact hy (by simp [sheetMass,z])
    simpa [s] using (ch y).mp he
  have ne : branch x 1 ≠ branch x (-1) := by
    unfold branch
    linarith [Real.sqrt_pos.mpr h]
  unfold fibreMass
  rw [finsum_eq_sum_of_support_subset _ sub]
  simp [s,ne,sheetFormula,ch,weight]

theorem mass_zero {x : ℝ} (hx : ¬0 < cubic x) : fibreMass x = 0 := by
  have z (y : ℝ) : sheetMass x y = 0 := by
    rw [sheetFormula]
    split
    · rename_i e
      rw [realLocus] at e
      have v : 2*y+1=0 := by nlinarith
      simp [nForm,v]
    · rfl
  simp [fibreMass,z]

theorem bothPositive : 0 < 2 * J (gap low) (gap mid) := by
  have h := periodBound
  rw [← periodIdentity,realPeriod,inner,outer] at h
  linarith

theorem fullPeriod : neronPeriod = omega37 := by
  let U := Ioo low mid ∪ Ioi high
  have ind : fibreMass = U.indicator weight := by
    ext x
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
      exact mass_eq ((positiveLocus x).mpr h)
    · rw [indicator_of_notMem h]
      exact mass_zero (fun k => h ((positiveLocus x).mp k))
  have i : IntegrableOn weight (Ioo low mid) := by
    by_contra h
    exact bothPositive.ne' (inner.symm.trans (integral_undef h))
  have j : IntegrableOn weight (Ioi high) := by
    by_contra h
    exact bothPositive.ne' (outer.symm.trans (integral_undef h))
  have ds : Disjoint (Ioo low mid) (Ioi high) := by
    apply disjoint_left.mpr
    intro x h k
    exact (not_lt_of_ge (h.2.trans mh37).le) k
  rw [neronPeriod,ind,integral_indicator (measurableSet_Ioo.union measurableSet_Ioi),
    setIntegral_union ds measurableSet_Ioi i j]
  exact periodIdentity

theorem massIntegrable : Integrable fibreMass := by
  by_contra h
  have t := fullPeriod
  rw [neronPeriod,integral_undef h] at t
  linarith [periodBound]

theorem fullPeriodBound : 4 < neronPeriod := by rw [fullPeriod]; exact periodBound

#print axioms fullPeriod
#print axioms fullPeriodBound
end
end FVLT.Curve37
