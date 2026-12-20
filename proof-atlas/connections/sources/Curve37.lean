import Taylor
import SmallQuotient
import Triad

noncomputable section
open WeierstrassCurve
namespace FVLT.Curve37
open FVLT.BSD

def E : Affine ℚ := ⟨0,0,1,-1,0⟩
theorem delta : E.Δ = 37 := by
  norm_num [E, Δ, b₂, b₄, b₆, b₈]
instance elliptic : E.IsElliptic := ⟨by rw [delta]; norm_num⟩
theorem equation (x y : ℚ) : E.Equation x y ↔ y^2+y=x^3-x := by
  rw [Affine.equation_iff]
  simp [E, sub_eq_add_neg]

theorem origin : E.Nonsingular 0 0 :=
  E.equation_iff_nonsingular.mp ((equation 0 0).mpr (by norm_num))

def P : E.Point := .some 0 0 origin
theorem nonzero : P ≠ 0 := by intro h; cases h

def count (p : ℕ) := 1 + ((List.range p).map fun x =>
  ((List.range p).filter fun y => (y*y+y+x)%p == (x*x*x)%p).length).sum

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem counts : count 2 = 5 ∧ count 3 = 7 ∧ count 5 = 8 ∧ count 37 = 39 := by
  decide +kernel

theorem read5 :
    let t := (6:ℤ) - count 5
    t = -2 ∧ t^2 - 5 = -1 ∧ t^2 - 2*5 = -6 := by
  rw [counts.2.2.1]
  decide

theorem correction5 {L : ℂ → ℂ} (hm : MeromorphicAt L 1) :
    let g := fun s => 1 - ((6:ℂ)-count 5)*invPower 5 s + 5*(invPower 5 s)^2
    meromorphicOrderAt (g*L) 1 = meromorphicOrderAt L 1 ∧
    lead (g*L) = 8/5 * lead L := by
  intro g
  have hg : AnalyticAt ℂ g 1 := by unfold g invPower; fun_prop
  have h : g 1 = 8/5 := by
    dsimp [g]
    rw [counts.2.2.1,center 5 (by norm_num)]
    norm_num
  rw [← h]
  exact unitEffect hm hg (by rw [h]; norm_num)

theorem first (rank : Module.finrank ℤ E.Point = 1) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      L 1 = 0 ∧ deriv L 1 ≠ 0 ∧ deriv L 1 = lead L := by
  obtain ⟨L,hL,ha,hr,hne,hj⟩ := analyticLeading E
  rw [rank] at hr hj
  have hd : deriv L 1 = lead L := by simpa using hj
  refine ⟨L,hL,ha,?_,hd.symm ▸ hne,hd⟩
  by_contra hn
  have hz := meromorphicOrderAt_mul_of_ne_zero (f := (1 : ℂ → ℂ)) ha hn
  rw [mul_one,hr] at hz
  norm_num at hz

#print axioms delta
#print axioms equation
#print axioms nonzero
#print axioms counts
#print axioms read5
#print axioms correction5
#print axioms first
end FVLT.Curve37
