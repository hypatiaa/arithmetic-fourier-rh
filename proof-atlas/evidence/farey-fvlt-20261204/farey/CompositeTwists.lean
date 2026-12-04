import CompositeEnergy

namespace FareyComposite
open Finset
open scoped Classical
noncomputable section
variable {q r : ℕ} [NeZero q] [NeZero r]

def twistSum (N g : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ h ∈ (Icc 1 (N/g)).filter (fun h => h.Coprime r),
    (mertens (N/(g*h)) : ℂ) * ψ h

/-- The exact gcd sector is a sum of deflated Mertens twists at the lower modulus. -/
theorem sectorAmplitude_eq_twists (N g : ℕ) (hg : 0 < g) (hq : g*r = q)
    (χ : DirichletCharacter ℂ q) :
    sectorAmplitude N g χ = ∑ ψ : DirichletCharacter ℂ r,
      if ψ.changeLevel (hq ▸ dvd_mul_left r g) = χ then characterWeight ψ * twistSum N g ψ
      else 0 := by
  classical
  have hr : r ∣ q := hq ▸ dvd_mul_left r g
  let s := (Icc 1 (N/g)).filter (fun h => h.Coprime r)
  have gh (h : ℕ) : (g*h).gcd q = g * h.gcd r := by rw [← hq, Nat.gcd_mul_left]
  have reindex : sectorAmplitude N g χ =
      ∑ h ∈ s, (mertens (N/(g*h)) : ℂ) * reducedTerm (g*h) χ := by
    symm
    apply sum_bij (fun h _ => g*h)
    · intro h hh
      obtain ⟨hI,hcop⟩ := mem_filter.mp hh
      obtain ⟨h1,hN⟩ := mem_Icc.mp hI
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hg h1,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hg).mp hN⟩, by
          rw [gh, show h.gcd r = 1 from hcop, mul_one]⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hg hab
    · intro k hk
      obtain ⟨hI,he⟩ := mem_filter.mp hk
      have hd : g ∣ k := he ▸ Nat.gcd_dvd_left k q
      have hmul := Nat.mul_div_cancel' hd
      refine ⟨k/g, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩, hmul⟩
      · exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hI).1 hd) hg
      · exact Nat.div_le_div_right (mem_Icc.mp hI).2
      · change (k/g).gcd r = 1
        apply Nat.eq_of_mul_eq_mul_left hg
        rw [← gh, hmul, he, mul_one]
    · intro _ _
      rfl
  have row (h : ℕ) (hh : h ∈ s) : reducedTerm (g*h) χ =
      ∑ ψ : DirichletCharacter ℂ r, if ψ.changeLevel hr = χ then
        ψ h * characterWeight ψ else 0 := by
    rw [← coefficient_row_reduced, show floorError (p := q) (g*h) = _ from
      funext (row_reduces hg hq rfl hr), coefficient_pullback]
    simp_rw [unit_row_coefficient h (mem_filter.mp hh).2]
  rw [reindex]
  calc
    _ = ∑ h ∈ s, ∑ ψ : DirichletCharacter ℂ r, (mertens (N/(g*h)) : ℂ) *
        (if ψ.changeLevel hr = χ then ψ h * characterWeight ψ else 0) := by
          apply sum_congr rfl
          intro h hh
          rw [row h hh, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ψ _
      by_cases hl : ψ.changeLevel hr = χ
      · simp only [hl, ite_true, twistSum, mul_sum, s]
        apply sum_congr rfl
        intro h _
        ring
      · simp [hl]

end
end FareyComposite
