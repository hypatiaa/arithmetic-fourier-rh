import FibreEnergy

namespace FareyComposite
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def momentEnergy {d r : ℕ} [NeZero d] [NeZero r] (hd : d ∣ r) : ℝ :=
  (fibreScale hd)^2 / (d.totient : ℝ) * ∑ b : (ZMod d)ˣ,
    (((fibreMoment hd b : ℝ) - fibreMoment hd ((-1)*b))/2)^2

private theorem weighted_cross_sq {ι : Type*} (S : Finset ι) (A B x y : ι → ℂ)
    {U V : ℝ} (hu : 0 ≤ U)
    (hx : ∀ i ∈ S, ‖x i‖ ≤ U) (hy : ∀ i ∈ S, ‖y i‖ ≤ V) :
    (∑ i ∈ S, crossEnergy (A i*x i) (B i*y i))^2 ≤
    (2*U*V)^2 * ((∑ i ∈ S, ‖A i‖^2) * ∑ i ∈ S, ‖B i‖^2) := by
  have step (i) (hi : i ∈ S) : |crossEnergy (A i*x i) (B i*y i)| ≤
      (2*U*V) * (‖A i‖*‖B i‖) := by
    rw [crossEnergy_eq, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ 2*‖(A i*x i)*conj (B i*y i)‖ := by gcongr; exact Complex.abs_re_le_norm _
      _ = (2*‖x i‖*‖y i‖)*(‖A i‖*‖B i‖) := by simp only [norm_mul, Complex.norm_conj]; ring
      _ ≤ _ := by gcongr <;> first | exact hx i hi | exact hy i hi
  have tri : |∑ i ∈ S, crossEnergy (A i*x i) (B i*y i)| ≤
      (2*U*V)*∑ i ∈ S, ‖A i‖*‖B i‖ := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum step)
  calc
    _ = |∑ i ∈ S, crossEnergy (A i*x i) (B i*y i)|^2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) tri 2
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq S _ _) (sq_nonneg _)

/-- All cutoff dependence in this bound comes from twists at N/g and N/h.
Both remaining factors can be evaluated solely with integer representatives. -/
theorem common_twist_bound {q r s d : ℕ} [NeZero q] [NeZero r] [NeZero s] [NeZero d]
    (N g h : ℕ) (hg : 0 < g) (hh : 0 < h) (hr : g*r = q) (hs : h*s = q)
    (hd : r.gcd s = d) (dr : d ∣ r) (ds : d ∣ s) {U V : ℝ} (hu : 0 ≤ U)
    (hx : ∀ ψ : DirichletCharacter ℂ d, ψ.Odd → ‖twistSum (N/g) 1 (ψ.changeLevel dr)‖ ≤ U)
    (hy : ∀ ψ : DirichletCharacter ℂ d, ψ.Odd → ‖twistSum (N/h) 1 (ψ.changeLevel ds)‖ ≤ V) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ))^2 ≤
    (2*U*V)^2 * (momentEnergy dr * momentEnergy ds) := by
  rw [sector_cross_eq_common_twists N g h hg hh hr hs hd]
  unfold momentEnergy
  rw [← odd_weight_energy dr, ← odd_weight_energy ds]
  apply weighted_cross_sq _ _ _ _ _ hu
  · intro ψ hm
    exact hx ψ (mem_filter.mp hm).2
  · intro ψ hm
    exact hy ψ (mem_filter.mp hm).2

end
end FareyComposite
