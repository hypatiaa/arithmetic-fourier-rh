import FibreMoment

namespace FareyComposite
open Finset
open scoped Classical
noncomputable section
variable {r d : ℕ} [NeZero r] [NeZero d]

def fibreScale (_hd : d ∣ r) : ℝ := -(d.totient : ℝ) / ((r : ℝ) * r.totient)

theorem weight_eq_scaled_coefficient (hd : d ∣ r) (ψ : DirichletCharacter ℂ d) :
    characterWeight (ψ.changeLevel hd) = (fibreScale hd : ℂ) *
      coefficient (fun b => (fibreMoment hd b : ℂ)) ψ := by
  rw [characterWeight_eq_fibre]
  unfold fibreScale coefficient
  push_cast
  have ht : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  field_simp

/-- Total odd weight before insertion of the Mertens twists. The profile
is integer-valued and independent of the Farey cutoff. -/
theorem odd_weight_energy (hd : d ∣ r) :
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
      ‖characterWeight (ψ.changeLevel hd)‖^2 =
    (fibreScale hd)^2 / (d.totient : ℝ) * ∑ b : (ZMod d)ˣ,
      (((fibreMoment hd b : ℝ) - fibreMoment hd ((-1)*b))/2)^2 := by
  let f : (ZMod d)ˣ → ℂ := fun b => (fibreMoment hd b : ℂ)
  have hc : (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
      ‖coefficient f ψ‖^2) = (d.totient : ℝ)⁻¹ * ∑ b, ‖oddPart f b‖^2 := by
    rw [← parseval]
    simp only [coefficient_oddPart, sum_filter]
    apply sum_congr rfl
    intro ψ _
    split_ifs <;> simp
  have hnorm (b : (ZMod d)ˣ) : ‖oddPart f b‖^2 =
      (((fibreMoment hd b : ℝ) - fibreMoment hd ((-1)*b))/2)^2 := by
    let t := ((fibreMoment hd b : ℝ) - fibreMoment hd ((-1)*b))/2
    have hb : oddPart f b = (t : ℂ) := by simp [oddPart, f, t]
    rw [hb, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [weight_eq_scaled_coefficient, norm_mul, mul_pow, ← mul_sum]
  rw [show (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
      ‖coefficient (fun b => (fibreMoment hd b : ℂ)) ψ‖^2) = _ from hc]
  simp_rw [hnorm]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv, mul_assoc]

theorem all_odd_weights_zero_iff (hd : d ∣ r) :
    (∀ ψ : DirichletCharacter ℂ d, ψ.Odd → characterWeight (ψ.changeLevel hd) = 0) ↔
      ∀ b : (ZMod d)ˣ, fibreMoment hd ((-1)*b) = fibreMoment hd b := by
  refine ⟨?_, fun h ψ ho => characterWeight_zero_of_even_fibres hd h ψ ho⟩
  intro hall b
  let f : (ZMod d)ˣ → ℂ := fun a => (fibreMoment hd a : ℂ)
  have hscale : fibreScale hd ≠ 0 := by
    unfold fibreScale
    have hdt := Nat.totient_pos.mpr (NeZero.pos d)
    have hrt := Nat.totient_pos.mpr (NeZero.pos r)
    exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hdt.ne'))
      (mul_ne_zero (by exact_mod_cast NeZero.ne r) (by exact_mod_cast hrt.ne'))
  have hh (ψ : DirichletCharacter ℂ d) : coefficient (oddPart f) ψ = 0 := by
    rw [coefficient_oddPart]
    split_ifs with ho
    · have hw := hall ψ ho
      rw [weight_eq_scaled_coefficient] at hw
      exact (mul_eq_zero.mp hw).resolve_left (by exact_mod_cast hscale)
    · rfl
  have hb := (inversion (oddPart f) b).symm
  simp only [hh, zero_mul, sum_const_zero] at hb
  have heq : (fibreMoment hd b : ℂ) = fibreMoment hd ((-1)*b) := by
    change (_ - _) / 2 = (0 : ℂ) at hb
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hb).resolve_right (by norm_num))
  exact_mod_cast heq.symm

end
end FareyComposite
