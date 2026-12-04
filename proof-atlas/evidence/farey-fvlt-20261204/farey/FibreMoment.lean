import CommonLevel

namespace FareyComposite
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {q r d : ℕ} [NeZero q] [NeZero r] [NeZero d]

/-- Sum the least nonnegative representatives of all units above b. -/
def fibreMoment (hd : d ∣ r) (b : (ZMod d)ˣ) : ℕ :=
  ∑ a ∈ (univ : Finset (ZMod r)ˣ).filter (fun a => ZMod.unitsMap hd a = b),
    (a : ZMod r).val

theorem fibre_weighted_sum (hd : d ∣ r) (ψ : DirichletCharacter ℂ d) :
    ∑ b : (ZMod d)ˣ, (fibreMoment hd b : ℂ) * conj (ψ b) =
    ∑ a : (ZMod r)ˣ, ((a : ZMod r).val : ℂ) * conj (ψ.changeLevel hd a) := by
  simp only [fibreMoment, Nat.cast_sum, sum_mul, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (ZMod.unitsMap hd a)]
  · simp [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The entire dependence of the lifted residue weight on the larger level
is a finite integer profile on the units of the smaller level. -/
theorem characterWeight_eq_fibre (hd : d ∣ r) (ψ : DirichletCharacter ℂ d) :
    characterWeight (ψ.changeLevel hd) =
      -((r.totient : ℂ)⁻¹ / r) *
        ∑ b : (ZMod d)ˣ, (fibreMoment hd b : ℂ) * conj (ψ b) := by
  rw [fibre_weighted_sum]
  unfold characterWeight coefficient residueWeight
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  ring

theorem characterWeight_zero_of_even_fibres (hd : d ∣ r)
    (he : ∀ b : (ZMod d)ˣ, fibreMoment hd ((-1)*b) = fibreMoment hd b)
    (ψ : DirichletCharacter ℂ d) (ho : ψ.Odd) :
    characterWeight (ψ.changeLevel hd) = 0 := by
  let f : (ZMod d)ˣ → ℂ := fun b => fibreMoment hd b
  have hzero : oddPart f = 0 := by
    funext b
    change ((fibreMoment hd b : ℂ) - (fibreMoment hd ((-1)*b) : ℂ)) / 2 = 0
    rw [he, sub_self, zero_div]
  have hc := coefficient_oddPart f ψ
  rw [hzero, ite_eq_left_iff.mpr (fun h => (h ho).elim)] at hc
  have hsum : ∑ b : (ZMod d)ˣ, (fibreMoment hd b : ℂ) * conj (ψ b) = 0 := by
    have ht : (d.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
    simpa [coefficient, f, ht] using hc.symm
  rw [characterWeight_eq_fibre, hsum, mul_zero]

/-- A shared level may carry odd characters and yet transmit no interference:
reflection symmetry of either integer fibre profile suffices at every cutoff. -/
theorem cross_zero_of_even_fibres (N g h : ℕ) {s : ℕ} [NeZero s]
    (hg : 0 < g) (hh : 0 < h) (hr : g*r = q) (hs : h*s = q) (hd : r.gcd s = d)
    (he : ∀ b : (ZMod d)ˣ, fibreMoment (hd ▸ Nat.gcd_dvd_left r s) ((-1)*b) =
      fibreMoment (hd ▸ Nat.gcd_dvd_left r s) b) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ) = 0 := by
  rw [sector_cross_eq_common_twists N g h hg hh hr hs hd]
  apply sum_eq_zero
  intro ψ hm
  simp only [twistAmplitude, characterWeight_zero_of_even_fibres _ he ψ (mem_filter.mp hm).2,
    zero_mul, crossEnergy_eq, Complex.zero_re, mul_zero]

end
end FareyComposite
