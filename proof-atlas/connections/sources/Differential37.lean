import Gauss37
namespace FVLT.Curve37
open MeasureTheory Real Set WeierstrassCurve
noncomputable section
set_option maxHeartbeats 1600000
theorem cubicFactors (x : ℝ) : cubic x = 4*(x-low)*(x-mid)*(x-high) := by
  obtain ⟨l,m,h,lm,mh⟩ := rootSpec
  unfold cubic at *
  have aux (a b : ℝ) (ab : a < b) (ea : 4*a^3-4*a+1=0) (eb : 4*b^3-4*b+1=0) :
      b^2+b*a+a^2=1 := by
    apply mul_left_cancel₀ (by linarith : 4*(b-a) ≠ 0)
    linear_combination eb-ea
  have i := aux low mid lm l m
  have j := aux low high (lm.trans mh) l h
  have s : low+mid+high=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr mh.ne')
    linear_combination j-i
  linear_combination l + 4*(x-low)*((x-mid)*s+i)

theorem realLocus (x y : ℝ) :
    (curve ℝ).toAffine.Equation x y ↔ (2*y+1)^2 = cubic x := by
  rw [Affine.equation_iff]
  simp [curve,cubic]
  constructor <;> intro h <;> linarith

theorem positiveLocus (x : ℝ) :
    0 < cubic x ↔ x ∈ Ioo low mid ∪ Ioi high := by
  obtain ⟨_,_,_,lm,mh⟩ := rootSpec
  rw [cubicFactors]
  simp only [mem_union,mem_Ioo,mem_Ioi]
  constructor
  · intro e
    by_cases i : x ≤ low
    · have k := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (by norm_num : (0:ℝ)≤4) (sub_nonpos.mpr i))
          (sub_nonpos.mpr (i.trans lm.le)))
          (sub_nonpos.mpr (i.trans (lm.trans mh).le))
      exact (not_lt_of_ge k e).elim
    by_cases j : x < mid
    · exact Or.inl ⟨by linarith,j⟩
    right
    by_contra! w
    have k := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) (sub_nonneg.mpr (le_of_not_ge i)))
        (sub_nonneg.mpr (le_of_not_gt j))) (sub_nonpos.mpr w)
    exact not_lt_of_ge k e
  · rintro (⟨u,v⟩|w)
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr u))
        (sub_neg.mpr v)) (sub_neg.mpr (v.trans mh))
    · exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr (lm.trans (mh.trans w))))
        (sub_pos.mpr (mh.trans w))) (sub_pos.mpr w)

def branch (x : ℝ) (s : ℝ) := (s*√(cubic x)-1)/2
def density (x : ℝ) := (√(cubic x))⁻¹
def nForm (y : ℝ) := (2*y+1)⁻¹

theorem chart {x : ℝ} (hx : 0 < cubic x) :
    (∀ y, (curve ℝ).toAffine.Equation x y ↔ y=branch x 1 ∨ y=branch x (-1)) ∧
    |nForm (branch x 1)| = density x ∧ |nForm (branch x (-1))| = density x := by
  have e := Real.sq_sqrt hx.le
  constructor
  · intro y
    rw [realLocus,← e,sq_eq_sq_iff_eq_or_eq_neg]
    unfold branch
    constructor
    · rintro (u|u)
      · left; linarith
      · right; linarith
    · rintro (u|u)
      · left; linarith
      · right; linarith
  · unfold nForm branch density
    rw [show 2*((1*√(cubic x)-1)/2)+1=√(cubic x) by ring,
        show 2*((-1*√(cubic x)-1)/2)+1= -√(cubic x) by ring]
    simp [abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Integrate the absolute invariant differential in the two x-graphs
over each of the two components. Endpoints and infinity are isolated
chart exceptions with zero one-dimensional mass. -/
def weight (x : ℝ) := |nForm (branch x 1)| + |nForm (branch x (-1))|
def realPeriod := (∫ x in Ioo low mid, weight x) + ∫ x in Ioi high, weight x

#print axioms cubicFactors
#print axioms positiveLocus
#print axioms chart
end
end FVLT.Curve37
