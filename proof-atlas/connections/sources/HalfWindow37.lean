import ShaDescent37
namespace FVLT.Curve37
open WeierstrassCurve FVLT.BSD
noncomputable section
set_option maxHeartbeats 1500000

theorem periodWindow : 27/5 < omega37 ∧ omega37 < 33/5 := by
  have l : low ∈ Set.Ioo (-(6:ℝ)/5) (-1) := roots.1.choose_spec.1
  have m : mid ∈ Set.Ioo ((1:ℝ)/5) (3/10) := roots.2.1.choose_spec.1
  have h : high ∈ Set.Ioo ((4:ℝ)/5) (9/10) := roots.2.2.choose_spec.1
  have a : 134/100 < (gap low:ℝ) ∧ (gap low:ℝ) < 145/100 := by
    change 134/100 < Real.sqrt (high-low) ∧ Real.sqrt (high-low) < 145/100
    have e := Real.sq_sqrt (show 0 ≤ high-low by linarith [l.2,h.1])
    constructor <;> nlinarith [Real.sqrt_nonneg (high-low),l.1,l.2,h.1,h.2]
  have b : 70/100 < (gap mid:ℝ) ∧ (gap mid:ℝ) < 84/100 := by
    change 70/100 < Real.sqrt (high-mid) ∧ Real.sqrt (high-mid) < 84/100
    have e := Real.sq_sqrt (show 0 ≤ high-mid by linarith [m.2,h.1])
    constructor <;> nlinarith [Real.sqrt_nonneg (high-mid),m.1,m.2,h.1,h.2]
  have u : (mean:ℝ) ≤ ((gap low:ℝ) + gap mid)/2 := by
    have t := NNReal.agm_le_agmSequences_snd (x:=gap low) (y:=gap mid) 0
    rw [NNReal.agmSequences_zero] at t
    exact_mod_cast t
  have v : Real.sqrt ((gap low:ℝ)*gap mid) ≤ (mean:ℝ) := by
    have t := NNReal.agmSequences_fst_le_agm (x:=gap low) (y:=gap mid) 0
    rw [NNReal.agmSequences_zero] at t
    have r : (↑(NNReal.sqrt (gap low * gap mid)):ℝ) ≤ (mean:ℝ) := t
    push_cast at r
    exact r
  have d : 96/100 < (mean:ℝ) := by
    apply lt_of_lt_of_le _ v
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [a.1,b.1]
  have p : 0 < (mean:ℝ) := by linarith
  exact ⟨(lt_div_iff₀ p).mpr (by linarith [a.2,b.2,Real.pi_gt_d2]),
    (div_lt_iff₀ p).mpr (by linarith [Real.pi_lt_d2])⟩

theorem halfWindow {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L) :
    1/2 < normalized L ∧ normalized L < 3/2 := by
  rw [normalize hc hd]
  have lo : 27/100 < omega37 * H P := by nlinarith [periodWindow.1,HP.1]
  have hi : omega37 * H P < 2/5 := by nlinarith [periodWindow.2,HP.2,HP.1]
  have p : 0 < omega37 * H P := by linarith
  exact ⟨(lt_div_iff₀ p).mpr (by linarith [interval37.2.1]),
    (div_lt_iff₀ p).mpr (by linarith [interval37.2.2])⟩

theorem halfFinish {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L)
    (odd : ¬ 2 ∣ shaOrder) (integral : ∃ k : ℕ, 2 * normalized L = (↑(shaOrder*k : ℕ):ℝ)) :
    shaOrder = 1 ∧ lead L =
      ((neronPeriod * regulator * shaOrder * T / (torsionOrder:ℝ)^2 : ℝ):ℂ) := by
  obtain ⟨k,hk⟩ := integral
  have w := halfWindow hc hd
  have a : 1 < shaOrder*k := by exact_mod_cast (show (1:ℝ) < ↑(shaOrder*k) by linarith [w.1])
  have b : shaOrder*k < 3 := by exact_mod_cast (show (↑(shaOrder*k):ℝ) < 3 by linarith [w.2])
  have e : shaOrder*k = 2 := by omega
  have one : shaOrder = 1 := ((Nat.dvd_prime Nat.prime_two).mp ⟨k,e.symm⟩).resolve_right
    (fun t => odd (t.symm ▸ dvd_refl 2))
  rw [e] at hk
  apply shaLeading hc hd
  refine ⟨1,?_⟩
  rw [one]
  norm_num at hk ⊢
  linarith

#print axioms halfFinish
end
end FVLT.Curve37
