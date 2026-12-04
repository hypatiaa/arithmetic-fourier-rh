import CommonTwistBound

namespace FareyComposite
open Finset
open scoped Classical
noncomputable section

/-- Sum the actual signed Mertens rows in one residue class. -/
def residueMass (Y r : ℕ) {d : ℕ} (b : ZMod d) : ℤ :=
  ∑ k ∈ (Icc 1 Y).filter (fun k => k.Coprime r),
    if (k : ZMod d) = b then mertens (Y/k) else 0

def imbalance (Y r d : ℕ) [NeZero d] : ℝ :=
  (∑ b : ZMod d, |(residueMass Y r b : ℝ) - residueMass Y r (-b)|) / 2

variable {r d : ℕ} [NeZero d]

theorem twist_eq_residueMass (Y : ℕ) (hd : d ∣ r) (ψ : DirichletCharacter ℂ d) :
    twistSum Y 1 (ψ.changeLevel hd) =
      ∑ b : ZMod d, (residueMass Y r b : ℂ) * ψ b := by
  simp only [twistSum, Nat.div_one, one_mul, residueMass, Int.cast_sum, sum_mul]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro k hk
  rw [sum_eq_single (k : ZMod d)]
  · have hc := (mem_filter.mp hk).2
    have he := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd (ZMod.unitOfCoprime k hc)
    simp only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd] at he
    simp [he]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem odd_twist_le_imbalance (Y : ℕ) (hd : d ∣ r) (ψ : DirichletCharacter ℂ d)
    (ho : ψ.Odd) : ‖twistSum Y 1 (ψ.changeLevel hd)‖ ≤ imbalance Y r d := by
  let a (b : ZMod d) : ℂ := residueMass Y r b
  have negSum : (∑ b : ZMod d, a (-b) * ψ b) = -(∑ b : ZMod d, a b * ψ b) := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.neg (ZMod d))
    intro b
    simp [ho.eval_neg]
  have twice : (2 : ℂ) * twistSum Y 1 (ψ.changeLevel hd) =
      ∑ b : ZMod d, (a b-a (-b)) * ψ b := by
    rw [twist_eq_residueMass, show (∑ b : ZMod d, (a b-a (-b)) * ψ b) =
      (∑ b, a b * ψ b) - ∑ b, a (-b) * ψ b by simp only [sub_mul, sum_sub_distrib], negSum]
    dsimp [a]
    ring
  have step (b : ZMod d) : ‖(a b-a (-b)) * ψ b‖ ≤
      |(residueMass Y r b : ℝ) - residueMass Y r (-b)| := by
    rw [norm_mul]
    have h := mul_le_mul_of_nonneg_left (ψ.norm_le_one b) (norm_nonneg (a b-a (-b)))
    have he : a b - a (-b) = (((residueMass Y r b : ℝ) - residueMass Y r (-b) : ℝ) : ℂ) := by
      simp [a]
    simpa only [mul_one, he, Complex.norm_real, Real.norm_eq_abs] using h
  have h := (norm_sum_le (univ : Finset (ZMod d)) _).trans (sum_le_sum (fun b _ => step b))
  rw [← twice, norm_mul] at h
  norm_num only [Complex.norm_ofNat] at h
  unfold imbalance
  linarith

theorem cross_sq_le_imbalance {q s : ℕ} [NeZero q] [NeZero r] [NeZero s]
    (N g h : ℕ) (hg : 0 < g) (hh : 0 < h) (hr : g*r = q) (hs : h*s = q)
    (hd : r.gcd s = d) (dr : d ∣ r) (ds : d ∣ s) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ))^2 ≤
    (2 * imbalance (N/g) r d * imbalance (N/h) s d)^2 *
      (momentEnergy dr * momentEnergy ds) := by
  apply common_twist_bound N g h hg hh hr hs hd dr ds
  · unfold imbalance
    positivity
  · exact odd_twist_le_imbalance (N/g) dr
  · exact odd_twist_le_imbalance (N/h) ds

end
end FareyComposite
