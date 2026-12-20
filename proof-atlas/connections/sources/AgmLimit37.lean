import Landen37
namespace FVLT.Curve37
open Real MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

theorem iterateJ {a b : ℝ≥0} (ha : 0<a) (hb : 0<b) (n : ℕ) :
    let z := NNReal.agmSequences a b n
    0 < z.1 ∧ 0 < z.2 ∧ J z.1 z.2 = J a b := by
  induction n generalizing a b with
  | zero =>
    dsimp only [NNReal.agmSequences_zero]
    refine ⟨by positivity,by positivity,?_⟩
    push_cast
    exact landen ha hb
  | succ n ih =>
    rw [NNReal.agmSequences_succ]
    obtain ⟨l,r,h⟩ := ih (a:=NNReal.sqrt (a*b)) (b:=(a+b)/2) (by positivity) (by positivity)
    refine ⟨l,r,h.trans ?_⟩
    push_cast
    exact landen ha hb

theorem gaussAGM {a b : ℝ≥0} (ha : 0<a) (hb : 0<b) :
    J a b = π/(2*(NNReal.agm a b:ℝ)) := by
  let z := NNReal.agmSequences a b
  let c : ℝ := NNReal.agm a b
  have p : 0 < c := NNReal.agm_pos ha hb
  have bounds (n : ℕ) : π/(2*((z n).2:ℝ)) ≤ J a b ∧ J a b ≤ π/(2*((z n).1:ℝ)) := by
    obtain ⟨l,_,j⟩ := iterateJ ha hb n
    rw [← j]
    exact sandwich l (NNReal.agmSequences_fst_le_snd n n)
  have f : Tendsto (fun n => ((z n).1:ℝ)) atTop (𝓝 c) :=
    NNReal.tendsto_coe.mpr NNReal.tendsto_agmSequences_fst_agm
  have g : Tendsto (fun n => ((z n).2:ℝ)) atTop (𝓝 c) :=
    NNReal.tendsto_coe.mpr NNReal.tendsto_agmSequences_snd_agm
  have nz : 2*c ≠ 0 := by positivity
  exact le_antisymm
    (ge_of_tendsto' (tendsto_const_nhds.div (f.const_mul 2) nz) fun n => (bounds n).2)
    (le_of_tendsto' (tendsto_const_nhds.div (g.const_mul 2) nz) fun n => (bounds n).1)
#print axioms gaussAGM
end
end FVLT.Curve37
