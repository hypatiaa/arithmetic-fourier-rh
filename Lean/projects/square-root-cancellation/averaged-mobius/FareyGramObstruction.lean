import FareyEnergyAssembly
import FloorIdentityWitness
import FareyAnchorMass

/-! Bounded squarefree coefficients with the exact floor identity can still
produce cubic retained Farey energy. -/

open Finset

namespace FareyGramObstruction

private theorem centralNumerators_eq_centralReduced (q : ℕ) :
    centralNumerators q = MobiusBand.centralReduced q := by
  ext a
  simp only [centralNumerators, reducedNumerators, MobiusBand.centralReduced,
    Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha, haq⟩, hc⟩, hl, hh⟩
    exact ⟨⟨ha, haq.le⟩, hc, hl, hh⟩
  · rintro ⟨⟨ha, _⟩, hc, hl, hh⟩
    have haq : a < q := by omega
    exact ⟨⟨⟨ha, haq⟩, hc⟩, hl, hh⟩

private theorem eventually_anchorMass :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c * (N : ℝ) ≤ anchorMass N := by
  simpa only [anchorMass, retainedDenominators, MobiusBand.fareyBand,
    centralNumerators_eq_centralReduced] using MobiusBand.eventually_farey_anchor_mass

private theorem readout_floorWitness {N : ℕ} (h : 2 * s₂ N + 1 ≤ s₁ N) (a q : ℕ) :
    readout N (floorWitness N) a q =
      ((s₂ N : ℝ)+1+(s₂ N : ℝ)) * column q 1 ((a : ℝ)/q) -
        (s₂ N : ℝ) * column q 2 ((a : ℝ)/q) := by
  unfold readout
  rw [floorWitness_column_sum h (fun j ↦ column q j ((a : ℝ)/q))]
  ring

/-- The explicit first-elements witness has cubic retained energy. Its
coefficient bound, support restriction, and exact floor identity all hold. -/
theorem fareyGramObstruction :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∀ d, floorWitness N d ≠ 0 → Squarefree d) ∧
      (∀ d, floorWitness N d ≠ 0 → d ∈ I₁ N ∨ d ∈ I₂ N) ∧
      (∀ d, |floorWitness N d| ≤ 1) ∧
      (∑ d ∈ Icc 1 N, floorWitness N d * (N / d : ℕ)) = 1 ∧
      c * (N : ℝ)^3 ≤ retainedEnergy N (floorWitness N) := by
  obtain ⟨Ns, hs⟩ := squarefree_blocks_eventually
  obtain ⟨c₁, hc₁, Na, ha⟩ := eventually_anchorMass
  refine ⟨c₁ * ((1/20 : ℝ)/8)^2, by positivity, max Ns (max Na 80), fun N hN ↦ ?_⟩
  have hnS := (le_max_left Ns (max Na 80)).trans hN
  have hnA := (le_max_left Na 80).trans ((le_max_right Ns (max Na 80)).trans hN)
  have hn80 := (le_max_right Na 80).trans ((le_max_right Ns (max Na 80)).trans hN)
  obtain ⟨hfloor, hcount⟩ := hs N hnS
  have hn80R : (80 : ℝ) ≤ N := by exact_mod_cast hn80
  have h₄ : 4 ≤ s₂ N := by
    exact_mod_cast (show (4 : ℝ) ≤ s₂ N by linarith)
  refine ⟨fun d ↦ floorWitness_squarefree (N := N) (d := d),
    fun d ↦ floorWitness_mem_blocks (N := N) (d := d),
    abs_floorWitness_le_one N, floorWitness_floor_sum hfloor, ?_⟩
  apply retainedEnergy_cubic_of_bounds (s := s₂ N) (c₀ := 1/20) _ h₄
    (by norm_num) hc₁.le _ (ha N hnA) (readout_floorWitness hfloor)
  linarith

theorem floorWitness_no_five_halves_bound :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ, ∀ N ≥ T,
      retainedEnergy N (floorWitness N) ≤ C * (N : ℝ)^(5/2 : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := fareyGramObstruction
  exact no_five_halves_bound_of_cubic hc (fun N hN ↦ (h N hN).2.2.2.2)

end FareyGramObstruction
