import FareyBlock

namespace FareyComposite
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {q : ℕ} [NeZero q]

theorem sector_eq_zero_of_no_descent (N g : ℕ) (hg : g ∈ q.divisors)
    (χ : DirichletCharacter ℂ q) (hn : ¬ χ.conductor ∣ q/g) :
    sectorAmplitude N g χ = 0 := by
  obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp hg
  have hpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq)
  have : NeZero (q/g) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd) hpos).ne'⟩
  rw [sectorAmplitude_eq_twists N g hpos (Nat.mul_div_cancel' hd)]
  apply sum_eq_zero
  intro ψ _
  split_ifs with he
  · exfalso
    apply hn
    rw [← he, DirichletCharacter.conductor_changeLevel]
    exact ψ.conductor_dvd_level
  · rfl

/-- A character of conductor f can receive contributions only from g dividing q/f. -/
theorem coefficient_eq_supported (N : ℕ) (χ : DirichletCharacter ℂ q) :
    coefficient (rankError N) χ =
      ∑ g ∈ (q/χ.conductor).divisors, sectorAmplitude N g χ := by
  rw [coefficient_eq_sector_sum]
  symm
  have hd := χ.conductor_dvd_level
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hquot := Nat.div_pos (Nat.le_of_dvd hq hd) (Nat.pos_of_ne_zero χ.conductor_ne_zero)
  apply sum_subset
  · intro g hg
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hg).1.trans (Nat.div_dvd_of_dvd hd), hq.ne'⟩
  · intro g hmem hnot
    apply sector_eq_zero_of_no_descent N g hmem χ
    intro hf
    apply hnot
    apply Nat.mem_divisors.mpr
    refine ⟨(Nat.dvd_div_iff_mul_dvd hd).2 ?_, hquot.ne'⟩
    simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd (Nat.mem_divisors.mp hmem).1).1 hf

theorem primitive_single_sector (N : ℕ) (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    coefficient (rankError N) χ = sectorAmplitude N 1 χ := by
  rw [coefficient_eq_supported, show χ.conductor = q from hp]
  simp [Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne q))]

theorem sector_pair_zero_of_no_common_conductor (N g h : ℕ)
    (hg : g ∈ q.divisors) (hh : h ∈ q.divisors) (χ : DirichletCharacter ℂ q)
    (hc : ¬ χ.conductor ∣ (q/g).gcd (q/h)) :
    sectorAmplitude N g χ * conj (sectorAmplitude N h χ) = 0 := by
  by_cases hf : χ.conductor ∣ q/g
  · have hnot : ¬χ.conductor ∣ q/h := fun x => hc (Nat.dvd_gcd hf x)
    simp [sector_eq_zero_of_no_descent N h hh χ hnot]
  · simp [sector_eq_zero_of_no_descent N g hg χ hf]

def sectorBudget (N : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  (((q/χ.conductor).divisors.card : ℕ) : ℝ) *
    ∑ g ∈ (q/χ.conductor).divisors, ‖sectorAmplitude N g χ‖^2

theorem coefficient_sq_le_sectorBudget (N : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖coefficient (rankError N) χ‖^2 ≤ sectorBudget N χ := by
  rw [coefficient_eq_supported]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := (q/χ.conductor).divisors)
      (f := fun g => ‖sectorAmplitude N g χ‖))

theorem block_le_sectorBudget (N : ℕ) (block : Finset ℕ+) (hN : ∀ q ∈ block, (q : ℕ) ≤ N) :
    ∑ q ∈ block, ((q : ℕ) : ℝ)⁻¹ * ∑ a : (ZMod (q : ℕ))ˣ, ‖rankError N a‖^2 ≤
    ∑ q ∈ block, (((q : ℕ).totient : ℝ) / (q : ℕ)) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q : ℕ))).filter DirichletCharacter.Odd,
        sectorBudget N χ := by
  rw [block_eq_odd_sectors N block hN]
  apply sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro χ _
  rw [← coefficient_eq_sector_sum]
  exact coefficient_sq_le_sectorBudget N χ

end
end FareyComposite
