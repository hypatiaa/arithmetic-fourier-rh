import ConductorSupport

namespace FareyComposite
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q]

def sectorSignal (N g : ℕ) (a : (ZMod q)ˣ) : ℂ :=
  ∑ k ∈ (Icc 1 N).filter (fun k => k.gcd q = g), (mertens (N/k) : ℂ) * floorError k a

theorem coefficient_sectorSignal (N g : ℕ) (χ : DirichletCharacter ℂ q) :
    coefficient (sectorSignal N g) χ = sectorAmplitude N g χ := by
  simp only [coefficient, sectorSignal, sum_mul, mul_assoc]
  rw [sum_comm, mul_sum]
  unfold sectorAmplitude
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, mul_left_comm, ← coefficient_row_reduced]
  rfl

def oddPart (f : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  (f a - f ((-1)*a))/2

theorem coefficient_oddPart (f : (ZMod q)ˣ → ℂ) (χ : DirichletCharacter ℂ q) :
    coefficient (oddPart f) χ = if χ.Odd then coefficient f χ else 0 := by
  have eqn : coefficient (oddPart f) χ =
      (coefficient f χ - χ (-1) * coefficient f χ)/2 := by
    rw [show χ (-1) = χ ((-1 : (ZMod q)ˣ) : ZMod q) from rfl,
      ← coefficient_translate f (-1 : (ZMod q)ˣ) χ]
    simp only [coefficient, oddPart, div_eq_mul_inv, sub_mul, sum_sub_distrib]
    simp_rw [show ∀ x y : ℂ, x * 2⁻¹ * y = x * y * 2⁻¹ by intros; ring, ← sum_mul]
    ring
  rw [eqn]
  split_ifs with ho
  · rw [show χ (-1) = -1 from ho]; ring
  · rw [show χ (-1) = 1 from (DirichletCharacter.even_or_odd χ).resolve_right ho]; ring

def crossEnergy (z w : ℂ) : ℝ := ‖z+w‖^2 - ‖z‖^2 - ‖w‖^2

theorem crossEnergy_eq (z w : ℂ) : crossEnergy z w = 2 * (z * conj w).re := by
  simp only [crossEnergy, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem mixed_parseval (f h : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, crossEnergy (coefficient f χ) (coefficient h χ) =
      (q.totient : ℝ)⁻¹ * ∑ a, crossEnergy (f a) (h a) := by
  have add (χ : DirichletCharacter ℂ q) : coefficient (fun a => f a + h a) χ =
      coefficient f χ + coefficient h χ := by
    simp only [coefficient, add_mul, sum_add_distrib, mul_add]
  simp only [crossEnergy, sum_sub_distrib, ← add, parseval, mul_sub]

/-- Summing over odd characters keeps the real, signed interaction of the two
actual Mertens-weighted gcd sectors. The right side uses only unit anchors. -/
theorem odd_cross_eq_unit_anchors (N g h : ℕ) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ) =
    (q.totient : ℝ)⁻¹ * ∑ a : (ZMod q)ˣ, crossEnergy
      (oddPart (sectorSignal N g) a) (oddPart (sectorSignal N h) a) := by
  rw [← mixed_parseval]
  simp only [coefficient_oddPart, coefficient_sectorSignal, sum_filter]
  apply sum_congr rfl
  intro χ _
  split_ifs <;> simp [crossEnergy]

/-- An exact evaluation of the odd-character diagonal, including N < q. -/
theorem odd_sector_energy (N g : ℕ) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      ‖sectorAmplitude N g χ‖^2 =
    (q.totient : ℝ)⁻¹ * ∑ a : (ZMod q)ˣ, ‖oddPart (sectorSignal N g) a‖^2 := by
  rw [← parseval]
  simp only [coefficient_oddPart, coefficient_sectorSignal, sum_filter]
  apply sum_congr rfl
  intro χ _
  split_ifs <;> simp

theorem odd_conductor_ge_three (χ : DirichletCharacter ℂ q) (ho : χ.Odd) :
    3 ≤ χ.conductor := by
  by_contra! h
  have hn := χ.conductor_ne_zero
  have hsmall : χ.conductor = 1 ∨ χ.conductor = 2 := by omega
  have hl := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter
    χ.conductor_dvd_level (a := (-1 : ℤ)) ⟨-1, 0, by simp⟩
  rw [χ.changeLevel_primitiveCharacter] at hl
  push_cast at hl
  rw [ZMod.neg_one_eq_one_iff.mpr hsmall, map_one, show χ (-1) = -1 from ho] at hl
  norm_num at hl

/-- On the odd part there is exactly zero interaction whenever the two
reduced moduli have gcd one or two. -/
theorem odd_cross_zero_of_small_gcd (N g h : ℕ) (hg : g ∈ q.divisors)
    (hh : h ∈ q.divisors) (hsmall : (q/g).gcd (q/h) ≤ 2) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ) = 0 := by
  apply sum_eq_zero
  intro χ hm
  have hlarge := odd_conductor_ge_three χ (mem_filter.mp hm).2
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hr : 0 < q/g := Nat.div_pos (Nat.le_of_dvd hq (Nat.mem_divisors.mp hg).1)
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hq)
  have hn : ¬ χ.conductor ∣ (q/g).gcd (q/h) := by
    intro hd
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (q/h) hr) hd
    omega
  rw [crossEnergy_eq, sector_pair_zero_of_no_common_conductor N g h hg hh χ hn]
  simp

end
end FareyComposite
