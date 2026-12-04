import LiuPadicCartanLocal

/-!
# FVLT Operator Symmetry: Exact Divisor-Sector Invariances & Symmetry-Breaking Witnesses

Formalizes the exact operator-symmetry identities and symmetry-breaking obstructions probed via
`fvlt-fourier v0.8.0` (`operator_symmetry`, `mode="signal"` and `mode="walk"`):

1. `fullEnergy` & `lineEnergy` nonnegativity and Cauchy–Schwarz inequality
   `lineEnergy S z ≤ fullEnergy S z` on every nonempty finite primitive-mode sector `S`.
2. `mirror_preserves_fullEnergy` & `mirror_preserves_lineEnergy`: chirality flip
   `z ↦ -(starRingEnd ℂ z)` (matching `[re, im] ↦ [-re, im]` in complex conjugate/reflection)
   preserves both `fullEnergy` and `lineEnergy` identically.
3. `scale_fullEnergy_eq` & `scale_lineEnergy_eq`: real scalar multiplication scales both
   `fullEnergy` and `lineEnergy` by exact `c ^ 2`.
4. `unit_perm_preserves_fullEnergy` & `unit_perm_preserves_lineEnergy`: any permutation preserving
   a sector `S` (modeling pushforward by `u ∈ (ℤ/Nℤ)ˣ`) leaves both energies strictly invariant.
5. `phase_twist_preserves_fullEnergy`: circular shifts twist primitive Fourier modes by unit-norm
   characters `‖u j‖ = 1` and therefore preserve `fullEnergy` identically.
6. `shift_breaks_lineEnergy_witness` & `tilt_breaks_dc_energy_witness`: explicit finite witnesses
   (`N = 4`) matching `n4_shift1` (`full = 2` preserved, `line: 0 ↦ 2`) and `n4_dc_tilt1`
   (`mean square: 4 ↦ 30`).

Prepared by `vision` (Antigravity / Gemini) for `saphir`. Zero RH or GRH assumptions.
-/

noncomputable section

namespace RHAssembly.OperatorSymmetry

open scoped BigOperators

/-- Full Fourier-sector energy `∑ j ∈ S, ‖z j‖^2` on a finite mode sector `S`. -/
def fullEnergy {ι : Type*} (S : Finset ι) (z : ι → ℂ) : ℝ :=
  ∑ j ∈ S, ‖z j‖ ^ 2

/-- Coherent line-projection energy `‖∑ j ∈ S, z j‖^2 / |S|` on a finite mode sector `S`. -/
def lineEnergy {ι : Type*} (S : Finset ι) (z : ι → ℂ) : ℝ :=
  ‖∑ j ∈ S, z j‖ ^ 2 / (S.card : ℝ)

/-- Chirality mirror transformation `z ↦ -conj(z)` (`[-re, im]`). -/
def mirrorZ {ι : Type*} (z : ι → ℂ) : ι → ℂ :=
  fun j => -(starRingEnd ℂ (z j))

theorem fullEnergy_nonneg {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    0 ≤ fullEnergy S z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lineEnergy_nonneg {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    0 ≤ lineEnergy S z :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Exact Cauchy–Schwarz domination `lineEnergy S z ≤ fullEnergy S z` on every nonempty sector. -/
theorem lineEnergy_le_fullEnergy {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (z : ι → ℂ) :
    lineEnergy S z ≤ fullEnergy S z := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [lineEnergy, div_le_iff₀ hcard_pos]
  have hnorm : ‖∑ j ∈ S, z j‖ ^ 2 ≤ (∑ j ∈ S, ‖z j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S z) 2
  have hcs : (∑ j ∈ S, ‖z j‖) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, ‖z j‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs' : (∑ j ∈ S, ‖z j‖) ^ 2 ≤ fullEnergy S z * (S.card : ℝ) := by
    rw [mul_comm] at hcs
    exact hcs
  exact hnorm.trans hcs'

theorem mirror_preserves_fullEnergy {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    fullEnergy S (mirrorZ z) = fullEnergy S z := by
  dsimp [fullEnergy, mirrorZ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_neg, Complex.norm_conj]

theorem mirror_preserves_lineEnergy {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    lineEnergy S (mirrorZ z) = lineEnergy S z := by
  dsimp [lineEnergy, mirrorZ]
  rw [Finset.sum_neg_distrib, ← map_sum (starRingEnd ℂ), norm_neg, Complex.norm_conj]

theorem scale_fullEnergy_eq {ι : Type*} (S : Finset ι) (c : ℝ) (z : ι → ℂ) :
    fullEnergy S (fun j => (c : ℂ) * z j) = c ^ 2 * fullEnergy S z := by
  dsimp [fullEnergy]
  have hpt : ∀ j ∈ S, ‖(c : ℂ) * z j‖ ^ 2 = c ^ 2 * ‖z j‖ ^ 2 := fun j _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]

theorem scale_lineEnergy_eq {ι : Type*} (S : Finset ι) (c : ℝ) (z : ι → ℂ) :
    lineEnergy S (fun j => (c : ℂ) * z j) = c ^ 2 * lineEnergy S z := by
  dsimp [lineEnergy]
  rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_div_assoc]

theorem unit_perm_preserves_fullEnergy
    {ι : Type*} (S : Finset ι) (σ : Equiv.Perm ι)
    (hmap : ∀ j ∈ S, σ j ∈ S) (hsurj : ∀ b ∈ S, ∃ a ∈ S, σ a = b) (z : ι → ℂ) :
    fullEnergy S (fun j => z (σ j)) = fullEnergy S z := by
  dsimp [fullEnergy]
  exact Finset.sum_bij (fun j _ => σ j) hmap (fun _ _ _ _ h => σ.injective h)
    (fun b hb => let ⟨a, ha, hab⟩ := hsurj b hb; ⟨a, ha, hab⟩) (fun _ _ => rfl)

theorem unit_perm_preserves_lineEnergy
    {ι : Type*} (S : Finset ι) (σ : Equiv.Perm ι)
    (hmap : ∀ j ∈ S, σ j ∈ S) (hsurj : ∀ b ∈ S, ∃ a ∈ S, σ a = b) (z : ι → ℂ) :
    lineEnergy S (fun j => z (σ j)) = lineEnergy S z := by
  dsimp [lineEnergy]
  have hsum : (∑ j ∈ S, z (σ j)) = ∑ j ∈ S, z j :=
    Finset.sum_bij (fun j _ => σ j) hmap (fun _ _ _ _ h => σ.injective h)
      (fun b hb => let ⟨a, ha, hab⟩ := hsurj b hb; ⟨a, ha, hab⟩) (fun _ _ => rfl)
  rw [hsum]

/-- Unit-modulus Fourier phase twists (circular signal shifts on primitive frequencies) preserve
`fullEnergy` identically. -/
theorem phase_twist_preserves_fullEnergy
    {ι : Type*} (S : Finset ι) (u z : ι → ℂ) (hu : ∀ j ∈ S, ‖u j‖ = 1) :
    fullEnergy S (fun j => u j * z j) = fullEnergy S z := by
  dsimp [fullEnergy]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [norm_mul, hu j hj, one_mul]

/-- Explicit `N = 4, q = 4` witness matching `n4_shift1` (`[2, 0, -2, 0]`, shifted by `1`):
multiplying primitive modes `(1, -1)` by unit phases `(i, -i)` gives `(i, i)`, keeping
`fullEnergy = 2` invariant while breaking `lineEnergy` from `0` to `2`. -/
theorem shift_breaks_lineEnergy_witness :
    let u : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    let z : Fin 2 → ℂ := ![1, -1]
    (∀ j : Fin 2, ‖u j‖ = 1) ∧
      fullEnergy Finset.univ z = 2 ∧
      fullEnergy Finset.univ (fun j => u j * z j) = 2 ∧
      lineEnergy Finset.univ z = 0 ∧
      lineEnergy Finset.univ (fun j => u j * z j) = 2 := by
  intro u z
  have hu : ∀ j : Fin 2, ‖u j‖ = 1 := by
    intro j
    fin_cases j <;> simp [u]
  have hfull0 : fullEnergy Finset.univ z = 2 := by
    dsimp [fullEnergy]
    rw [Fin.sum_univ_two]
    simp [z]
    norm_num
  have hfull1 : fullEnergy Finset.univ (fun j => u j * z j) = 2 := by
    rw [phase_twist_preserves_fullEnergy Finset.univ u z (fun j _ => hu j), hfull0]
  have hline0 : lineEnergy Finset.univ z = 0 := by
    dsimp [lineEnergy]
    rw [Fin.sum_univ_two]
    simp [z]
  have hline1 : lineEnergy Finset.univ (fun j => u j * z j) = 2 := by
    dsimp [lineEnergy]
    rw [Fin.sum_univ_two]
    simp [u, z]
    have htwo : Complex.I + Complex.I = (2 : ℂ) * Complex.I := by ring
    rw [htwo, norm_mul]
    norm_num
  exact ⟨hu, hfull0, hfull1, hline0, hline1⟩

/-- Explicit `N = 4` tilt witness matching `n4_dc_tilt1` (`[2, 2, 2, 2]` tilted by `t ↦ t`):
total mean-square energy increases strictly from `4` to `30`. -/
theorem tilt_breaks_dc_energy_witness :
    ((2 : ℝ) ^ 2 + 2 ^ 2 + 2 ^ 2 + 2 ^ 2) / 4 = 4 ∧
      (((1 : ℝ) * 2) ^ 2 + (2 * 2) ^ 2 + (3 * 2) ^ 2 + (4 * 2) ^ 2) / 4 = 30 ∧
      (4 : ℝ) < 30 := by
  norm_num

end RHAssembly.OperatorSymmetry
