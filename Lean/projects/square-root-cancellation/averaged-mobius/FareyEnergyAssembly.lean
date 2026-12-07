import CenteredColumnLowerBound

/-! Transfer the pointwise centered-column lower bound to the exact retained
Farey energy. The global count and the signed block populations enter separately. -/

open Finset

noncomputable section

namespace FareyGramObstruction

def retainedDenominators (N : ℕ) : Finset ℕ := Ioc (N/8) (N/4)

def reducedNumerators (q : ℕ) : Finset ℕ :=
  (Ico 1 q).filter fun a ↦ a.Coprime q

def centralNumerators (q : ℕ) : Finset ℕ :=
  (reducedNumerators q).filter fun a ↦ q ≤ 4*a ∧ 4*a ≤ 3*q

def anchorMass (N : ℕ) : ℝ :=
  ∑ q ∈ retainedDenominators N, (centralNumerators q).card / (q : ℝ)

/-- Centered divisor-column output at the actual reduced anchor a/q. -/
def readout (N : ℕ) (f : ℕ → ℤ) (a q : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 N, (f d : ℝ) * column q (N/d) ((a : ℝ)/q)

/-- The full weighted energy on the retained denominator band. -/
def retainedEnergy (N : ℕ) (f : ℕ → ℤ) : ℝ :=
  ∑ q ∈ retainedDenominators N, (1 / (q : ℝ)) *
    ∑ a ∈ reducedNumerators q, (readout N f a q)^2

private theorem centralNumerators_data {a q : ℕ} (ha : a ∈ centralNumerators q) :
    1 ≤ a ∧ a < q ∧ (1/4 : ℝ) ≤ (a : ℝ)/q ∧ (a : ℝ)/q ≤ 3/4 := by
  obtain ⟨ha, hlo, hhi⟩ := mem_filter.mp ha
  obtain ⟨ha₁, haq⟩ := mem_Ico.mp (mem_filter.mp ha).1
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlow : (q : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast hlo
  have hhigh : 4 * (a : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast hhi
  exact ⟨ha₁, haq, (le_div_iff₀ hq).2 (by linarith), (div_le_iff₀ hq).2 (by linarith)⟩

/-- The centered-column separation contributes at every central reduced anchor. -/
theorem retainedEnergy_ge_anchorMass {N s : ℕ} (f : ℕ → ℤ) (hs : 4 ≤ s)
    (hread : ∀ a q, readout N f a q =
      ((s : ℝ)+1+(s : ℝ)) * column q 1 ((a : ℝ)/q) -
        (s : ℝ) * column q 2 ((a : ℝ)/q)) :
    ((s : ℝ)/8)^2 * anchorMass N ≤ retainedEnergy N f := by
  unfold anchorMass retainedEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  let M := ((s : ℝ)/8)^2
  calc
    M * ((centralNumerators q).card / (q : ℝ)) =
        (1 / (q : ℝ)) * ∑ _a ∈ centralNumerators q, M := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (1 / (q : ℝ)) * ∑ a ∈ centralNumerators q, (readout N f a q)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨h₁, h₂, h₃, h₄⟩ := centralNumerators_data ha
      rw [hread a q]
      exact central_column_energy h₁ h₂ h₃ h₄ hs
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ ↦ sq_nonneg _)

/-- A linear block population and a linear anchor mass give cubic growth. -/
theorem retainedEnergy_cubic_of_bounds {N s : ℕ} {c₀ c₁ : ℝ}
    (f : ℕ → ℤ) (hs : 4 ≤ s) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hpop : c₀ * (N : ℝ) ≤ (s : ℝ)) (hmass : c₁ * (N : ℝ) ≤ anchorMass N)
    (hread : ∀ a q, readout N f a q =
      ((s : ℝ)+1+(s : ℝ)) * column q 1 ((a : ℝ)/q) -
        (s : ℝ) * column q 2 ((a : ℝ)/q)) :
    (c₁ * (c₀ / 8)^2) * (N : ℝ)^3 ≤ retainedEnergy N f := by
  have hp : (c₀ * (N : ℝ)/8)^2 ≤ ((s : ℝ)/8)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc
    _ = (c₀ * (N : ℝ)/8)^2 * (c₁ * (N : ℝ)) := by ring
    _ ≤ ((s : ℝ)/8)^2 * anchorMass N :=
      mul_le_mul hp hmass (by positivity) (by positivity)
    _ ≤ _ := retainedEnergy_ge_anchorMass f hs hread

/-- In particular, the exponent 2 + 1/2 cannot bound a cubic lower estimate. -/
theorem no_five_halves_bound_of_cubic {E : ℕ → ℝ} {c : ℝ} {M : ℕ}
    (hc : 0 < c) (hE : ∀ N ≥ M, c * (N : ℝ)^3 ≤ E N) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ, ∀ N ≥ T, E N ≤ C * (N : ℝ)^(5/2 : ℝ) := by
  rintro ⟨C, hC, T, hU⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max (M : ℝ) T) (max 1 (C/c)))
  have hkM : M ≤ k := by
    exact_mod_cast ((le_max_left (M : ℝ) T).trans
      ((le_max_left _ _).trans hk.le) : (M : ℝ) ≤ k)
  have hkT : T ≤ k := by
    exact_mod_cast ((le_max_right (M : ℝ) T).trans
      ((le_max_left _ _).trans hk.le) : (T : ℝ) ≤ k)
  have hkR : (0 : ℝ) < k := by
    exact zero_lt_one.trans_le ((le_max_left (1 : ℝ) (C/c)).trans
      ((le_max_right _ _).trans hk.le))
  have hk1 : 1 ≤ k := by exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hkR.ne')
  have hkk : k ≤ k*k := by simpa using Nat.mul_le_mul_left k hk1
  have hpow : (((k*k : ℕ) : ℝ) ^ (5/2 : ℝ)) = (k : ℝ)^5 := by
    rw [Nat.cast_mul, ← pow_two, ← Real.rpow_natCast_mul hkR.le]
    norm_num
  have hlow := hE (k*k) (hkM.trans hkk)
  have hhi := hU (k*k) (hkT.trans hkk)
  rw [hpow] at hhi
  push_cast at hlow
  have hscale : C < (k : ℝ)*c := by
    apply (div_lt_iff₀ hc).mp
    exact ((le_max_right (1 : ℝ) (C/c)).trans (le_max_right _ _)).trans_lt hk
  have hgt := mul_lt_mul_of_pos_right hscale (pow_pos hkR 5)
  linarith

end FareyGramObstruction
