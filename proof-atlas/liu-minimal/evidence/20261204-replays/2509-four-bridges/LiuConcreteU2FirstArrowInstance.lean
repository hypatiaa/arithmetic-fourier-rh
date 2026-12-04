import LiuFirstArrowGramClosure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Liu Concrete Rank-2 U(2) First-Arrow Instance (D = 11)

Formalizes Sol's Deliverable 4 from `FVLT_MOBIUS_BETTI_AUDIT_20261204/REPORT.md`:
1. Constructs the explicit rank-2 Hilbert space `E := EuclideanSpace ℂ (Fin 2)` carrying the
   symmetrized rank-2 `U(2)` / `D = 11` even Hermitian Gram model
   `H_sym = [[4, √6], [√6, 3]]` (from `T_(2+i) = [[4, 2], [3, 3]]`, `W_U = diag(1/8, 1/12)`).
2. Exhibits the exact orthonormal eigenbasis `e₁ = (√3, √2)/√5`, `e₂ = (√2, -√3)/√5` with
   eigenvalues `6` and `1` (`H_sym = 6 |e₁⟩⟨e₁| + 1 |e₂⟩⟨e₂|`).
3. Constructs `U_u2 := I + (1/60) H_sym` and `T_pert := (1/30) H_sym + (1/3600) H_sym²`
   directly from the matrix entries, proves `U_u2` and `T_pert` act diagonally on `{e₁, e₂}`
   with `(11/10, 61/60)` and `(21/100, 121/3600)`, proves `‖T_pert‖ ≤ 1/4`, and **proves**
   the exact Gram identity:
   `∀ y : E, ‖U_u2 y‖² = (1⁻¹ * ‖p e₁‖²) * Re ⟨y, (id + T_pert) y⟩`.
4. Constructs an explicit `LiuLatticeReconstruction.LocalMoveSystem (Fin 2) Unit` (`placeQ = 4`,
   `k = 1`, `η = 1/4 < 1/3`) and **instantiates `LiuFirstArrowGramClosure.end_to_end_first_arrow_coercivity`**
   unconditionally, yielding `∀ y, (1/2) * ‖y‖² ≤ ‖U_u2 y‖²` and `Function.Injective U_u2`.

Scope note: this closes the local finite-rank pairing gap in `end_to_end_first_arrow_coercivity`
by exhibiting concrete objects and proving their Gram identity; Liu's global infinite-dimensional
`U(m, m) / U(n)` automorphic first-arrow estimate remains open.
-/

namespace FVLT.LiuConcreteU2

open scoped ENNReal NNReal InnerProductSpace

abbrev E := EuclideanSpace ℂ (Fin 2)

/-- First unit eigenvector `e₁ = (√3 / √5, √2 / √5)` (eigenvalue `6` of `H_sym`). -/
noncomputable def e₁ : E :=
  !₂[((Real.sqrt 3 / Real.sqrt 5 : ℝ) : ℂ), ((Real.sqrt 2 / Real.sqrt 5 : ℝ) : ℂ)]

/-- Second unit eigenvector `e₂ = (√2 / √5, -√3 / √5)` (eigenvalue `1` of `H_sym`). -/
noncomputable def e₂ : E :=
  !₂[((Real.sqrt 2 / Real.sqrt 5 : ℝ) : ℂ), -((Real.sqrt 3 / Real.sqrt 5 : ℝ) : ℂ)]

lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 :=
  (Real.sqrt_pos.mpr (by norm_num)).ne'

lemma e₁_inner_self : ⟪e₁, e₁⟫_ℂ = 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, Complex.conj_ofReal]
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hreal : (Real.sqrt 3 / Real.sqrt 5) * (Real.sqrt 3 / Real.sqrt 5) +
      (Real.sqrt 2 / Real.sqrt 5) * (Real.sqrt 2 / Real.sqrt 5) = 1 := by
    rw [← sq, ← sq, div_pow, div_pow, h3, h2, h5]
    norm_num
  have hcast : (((Real.sqrt 3 / Real.sqrt 5 : ℝ) * (Real.sqrt 3 / Real.sqrt 5) +
      (Real.sqrt 2 / Real.sqrt 5) * (Real.sqrt 2 / Real.sqrt 5) : ℝ) : ℂ) = (1 : ℂ) := by
    exact_mod_cast hreal
  simpa using hcast

lemma e₂_inner_self : ⟪e₂, e₂⟫_ℂ = 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, e₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, Complex.conj_ofReal, map_neg]
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hreal : (Real.sqrt 2 / Real.sqrt 5) * (Real.sqrt 2 / Real.sqrt 5) +
      (-(Real.sqrt 3 / Real.sqrt 5)) * (-(Real.sqrt 3 / Real.sqrt 5)) = 1 := by
    rw [neg_mul_neg, ← sq, ← sq, div_pow, div_pow, h2, h3, h5]
    norm_num
  have hcast : (((Real.sqrt 2 / Real.sqrt 5 : ℝ) * (Real.sqrt 2 / Real.sqrt 5) +
      (-(Real.sqrt 3 / Real.sqrt 5)) * (-(Real.sqrt 3 / Real.sqrt 5)) : ℝ) : ℂ) = (1 : ℂ) := by
    exact_mod_cast hreal
  simpa using hcast

lemma e₁_inner_e₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, e₁, e₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, Complex.conj_ofReal]
  norm_cast
  ring

lemma e₂_inner_e₁ : ⟪e₂, e₁⟫_ℂ = 0 := by
  rw [← inner_conj_symm, e₁_inner_e₂, map_zero]

lemma norm_e₁ : ‖e₁‖ = 1 := by
  have h : (‖e₁‖ ^ 2 : ℝ) = Complex.re ⟪e₁, e₁⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) e₁).symm
  rw [e₁_inner_self, Complex.one_re] at h
  nlinarith [norm_nonneg e₁]

lemma norm_e₂ : ‖e₂‖ = 1 := by
  have h : (‖e₂‖ ^ 2 : ℝ) = Complex.re ⟪e₂, e₂⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) e₂).symm
  rw [e₂_inner_self, Complex.one_re] at h
  nlinarith [norm_nonneg e₂]

/-- Any vector `y : E` expands cleanly in `{e₁, e₂}`:
`y = ⟪e₁, y⟫ • e₁ + ⟪e₂, y⟫ • e₂`. -/
lemma eq_spectral_expansion (y : E) :
    y = ⟪e₁, y⟫_ℂ • e₁ + ⟪e₂, y⟫_ℂ • e₂ := by
  ext i
  have h3 : (Real.sqrt 3 / Real.sqrt 5) ^ 2 + (Real.sqrt 2 / Real.sqrt 5) ^ 2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h3C : (((Real.sqrt 3 / Real.sqrt 5 : ℝ) : ℂ) ^ 2 +
      ((Real.sqrt 2 / Real.sqrt 5 : ℝ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast h3
  fin_cases i
  · change y 0 =
      (⟪e₁, y⟫_ℂ • e₁ + ⟪e₂, y⟫_ℂ • e₂) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_two, e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      Complex.conj_ofReal, map_neg]
    linear_combination -(y 0) * h3C
  · change y 1 =
      (⟪e₁, y⟫_ℂ • e₁ + ⟪e₂, y⟫_ℂ • e₂) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_two, e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      Complex.conj_ofReal, map_neg]
    linear_combination -(y 1) * h3C

/-- Orthogonal linear combination norm squared: `‖a • e₁ + b • e₂‖² = ‖a‖² + ‖b‖²`. -/
lemma norm_sq_lincomb (a b : ℂ) :
    ‖a • e₁ + b • e₂‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have horth : ⟪a • e₁, b • e₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, e₁_inner_e₂, mul_zero, mul_zero]
  have hreal : inner ℝ (a • e₁) (b • e₂) = 0 := by
    change RCLike.re ⟪a • e₁, b • e₂⟫_ℂ = 0
    rw [horth, map_zero]
  rw [norm_add_sq_real, hreal, mul_zero, add_zero]
  rw [norm_smul, norm_smul, norm_e₁, norm_e₂, mul_one, mul_one]

lemma norm_sq_spectral (y : E) :
    ‖y‖ ^ 2 = ‖⟪e₁, y⟫_ℂ‖ ^ 2 + ‖⟪e₂, y⟫_ℂ‖ ^ 2 := by
  conv_lhs => rw [eq_spectral_expansion y]
  exact norm_sq_lincomb ⟪e₁, y⟫_ℂ ⟪e₂, y⟫_ℂ

/-- Inner product of two orthogonal combinations `(c₁ • e₁ + c₂ • e₂)` and `(d₁ • e₁ + d₂ • e₂)`. -/
lemma inner_lincomb (c₁ c₂ d₁ d₂ : ℂ) :
    ⟪c₁ • e₁ + c₂ • e₂, d₁ • e₁ + d₂ • e₂⟫_ℂ = star c₁ * d₁ + star c₂ * d₂ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    e₁_inner_self, e₂_inner_self, e₁_inner_e₂, e₂_inner_e₁, mul_one, mul_zero, add_zero, zero_add]
  simp only [Complex.star_def]
  ring

/-- Concrete Hermitian matrix action `H_sym = [[4, √6], [√6, 3]]` on `E`. -/
noncomputable def H_sym : E →L[ℂ] E :=
  let f : E →ₗ[ℂ] E :=
    { toFun := fun y =>
        !₂[4 * y 0 + (Real.sqrt 6 : ℂ) * y 1, (Real.sqrt 6 : ℂ) * y 0 + 3 * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y => by ext i; fin_cases i <;> simp <;> ring }
  f.toContinuousLinearMap

/-- Rank-1 orthogonal projection onto `e₁`. -/
noncomputable def proj_e₁ : E →L[ℂ] E :=
  let f : E →ₗ[ℂ] E :=
    { toFun := fun y => ⟪e₁, y⟫_ℂ • e₁
      map_add' := fun x y => by simp [inner_add_right, add_smul]
      map_smul' := fun c y => by simp [inner_smul_right, smul_smul] }
  f.toContinuousLinearMap

/-- Concrete local operator `U_u2 = I + (1 / 60) H_sym`. -/
noncomputable def U_u2 : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E + ((1 / 60 : ℂ)) • H_sym

/-- Concrete off-diagonal Gram perturbation `T_pert = (1 / 30) H_sym + (1 / 3600) H_sym²`. -/
noncomputable def T_pert : E →L[ℂ] E :=
  ((1 / 30 : ℂ)) • H_sym + ((1 / 3600 : ℂ)) • (H_sym.comp H_sym)

lemma sqrt6_mul_sqrt2 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
  have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [h6, mul_assoc, h2, mul_comm]

lemma sqrt6_mul_sqrt3 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [h6, mul_assoc, h3, mul_comm]

lemma H_sym_e₁ : H_sym e₁ = (6 : ℂ) • e₁ := by
  ext i
  have h62 : ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 * ((Real.sqrt 3 : ℝ) : ℂ) := by
    exact_mod_cast sqrt6_mul_sqrt2
  have h63 : ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    exact_mod_cast sqrt6_mul_sqrt3
  have hs5C : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt5_ne_zero
  fin_cases i
  · change 4 * ((Real.sqrt 3 / Real.sqrt 5 : ℝ) : ℂ) +
        ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 2 / Real.sqrt 5 : ℝ) : ℂ) =
      (6 : ℂ) * ((Real.sqrt 3 / Real.sqrt 5 : ℝ) : ℂ)
    push_cast
    field_simp [hs5C]
    linear_combination h62
  · change ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 3 / Real.sqrt 5 : ℝ) : ℂ) +
        3 * ((Real.sqrt 2 / Real.sqrt 5 : ℝ) : ℂ) =
      (6 : ℂ) * ((Real.sqrt 2 / Real.sqrt 5 : ℝ) : ℂ)
    push_cast
    field_simp [hs5C]
    linear_combination h63

lemma H_sym_e₂ : H_sym e₂ = (1 : ℂ) • e₂ := by
  ext i
  have h62 : ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 * ((Real.sqrt 3 : ℝ) : ℂ) := by
    exact_mod_cast sqrt6_mul_sqrt2
  have h63 : ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    exact_mod_cast sqrt6_mul_sqrt3
  have hs5C : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt5_ne_zero
  fin_cases i
  · change 4 * ((Real.sqrt 2 / Real.sqrt 5 : ℝ) : ℂ) +
        ((Real.sqrt 6 : ℝ) : ℂ) * (-((Real.sqrt 3 / Real.sqrt 5 : ℝ) : ℂ)) =
      (1 : ℂ) * ((Real.sqrt 2 / Real.sqrt 5 : ℝ) : ℂ)
    push_cast
    field_simp [hs5C]
    linear_combination -h63
  · change ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 2 / Real.sqrt 5 : ℝ) : ℂ) +
        3 * (-((Real.sqrt 3 / Real.sqrt 5 : ℝ) : ℂ)) =
      (1 : ℂ) * (-((Real.sqrt 3 / Real.sqrt 5 : ℝ) : ℂ))
    push_cast
    field_simp [hs5C]
    linear_combination h62

/-- Spectral diagonalization of the matrix `H_sym = [[4, √6], [√6, 3]]` on `{e₁, e₂}`. -/
theorem H_sym_spectral_action (y : E) :
    H_sym y = ((6 : ℂ) * ⟪e₁, y⟫_ℂ) • e₁ + ((1 : ℂ) * ⟪e₂, y⟫_ℂ) • e₂ := by
  conv_lhs => rw [eq_spectral_expansion y]
  rw [map_add, map_smul, map_smul, H_sym_e₁, H_sym_e₂, smul_smul, smul_smul]
  ring_nf

lemma U_u2_spectral_action (y : E) :
    U_u2 y = ((11 / 10 : ℂ) * ⟪e₁, y⟫_ℂ) • e₁ + ((61 / 60 : ℂ) * ⟪e₂, y⟫_ℂ) • e₂ := by
  unfold U_u2
  simp only [FunLike.coe_add, ContinuousLinearMap.coe_id',
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, id_eq, H_sym_spectral_action]
  conv_lhs =>
    arg 1
    rw [eq_spectral_expansion y]
  simp only [smul_add, smul_smul]
  module

lemma T_pert_spectral_action (y : E) :
    T_pert y = ((21 / 100 : ℂ) * ⟪e₁, y⟫_ℂ) • e₁ + ((121 / 3600 : ℂ) * ⟪e₂, y⟫_ℂ) • e₂ := by
  unfold T_pert
  have hH2 : (H_sym.comp H_sym) y = ((36 : ℂ) * ⟪e₁, y⟫_ℂ) • e₁ + ((1 : ℂ) * ⟪e₂, y⟫_ℂ) • e₂ := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [H_sym_spectral_action y, map_add, map_smul, map_smul, H_sym_e₁, H_sym_e₂, smul_smul, smul_smul]
    congr 1 <;> rw [← smul_eq_mul] <;> ring_nf
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, H_sym_spectral_action, hH2, smul_add, smul_smul]
  module

lemma id_add_T_pert_spectral_action (y : E) :
    (ContinuousLinearMap.id ℂ E + T_pert) y =
      ((121 / 100 : ℂ) * ⟪e₁, y⟫_ℂ) • e₁ + ((3721 / 3600 : ℂ) * ⟪e₂, y⟫_ℂ) • e₂ := by
  simp only [FunLike.coe_add, ContinuousLinearMap.coe_id', Pi.add_apply, id_eq,
    T_pert_spectral_action]
  conv_lhs =>
    arg 1
    rw [eq_spectral_expansion y]
  module

lemma norm_T_pert_le : ‖T_pert‖ ≤ (1 / 4 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound T_pert (by norm_num) fun y => ?_
  have hsq : ‖T_pert y‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖y‖) ^ 2 := by
    rw [T_pert_spectral_action y, norm_sq_lincomb]
    have hnorm1 : ‖(21 / 100 : ℂ) * ⟪e₁, y⟫_ℂ‖ ^ 2 = ((21 / 100 : ℝ) ^ 2) * ‖⟪e₁, y⟫_ℂ‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      norm_num
    have hnorm2 : ‖(121 / 3600 : ℂ) * ⟪e₂, y⟫_ℂ‖ ^ 2 = ((121 / 3600 : ℝ) ^ 2) * ‖⟪e₂, y⟫_ℂ‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      norm_num
    rw [hnorm1, hnorm2, mul_pow, norm_sq_spectral y]
    have hc1 : (0 : ℝ) ≤ ‖⟪e₁, y⟫_ℂ‖ ^ 2 := sq_nonneg _
    have hc2 : (0 : ℝ) ≤ ‖⟪e₂, y⟫_ℂ‖ ^ 2 := sq_nonneg _
    nlinarith [hc1, hc2]
  have h1 : 0 ≤ ‖T_pert y‖ := norm_nonneg _
  have h2 : 0 ≤ (1 / 4 : ℝ) * ‖y‖ := by positivity
  nlinarith [sq_nonneg (‖T_pert y‖ - (1 / 4 : ℝ) * ‖y‖)]

lemma proj_e₁_apply (y : E) : proj_e₁ y = ⟪e₁, y⟫_ℂ • e₁ := rfl

lemma proj_e₁_idem (y : E) : proj_e₁ (proj_e₁ y) = proj_e₁ y := by
  rw [proj_e₁_apply, proj_e₁_apply, inner_smul_right, e₁_inner_self, mul_one]

lemma proj_e₁_selfadj (x y : E) : ⟪proj_e₁ x, y⟫_ℂ = ⟪x, proj_e₁ y⟫_ℂ := by
  rw [proj_e₁_apply, proj_e₁_apply, inner_smul_left, inner_smul_right]
  rw [show (starRingEnd ℂ) ⟪e₁, x⟫_ℂ = ⟪x, e₁⟫_ℂ from inner_conj_symm x e₁]
  ring

/-- Concrete local 2-lattice involution system `u2MoveSystem` (`std = 0`, `index 1 = 4`, `placeQ = 4`). -/
def u2MoveSystem : LiuLatticeReconstruction.LocalMoveSystem (Fin 2) Unit where
  index x := if x = 0 then 1 else 4
  idx_pos x := by fin_cases x <;> decide
  std := 0
  std_idx := rfl
  idx_eq_one x hx := by fin_cases x <;> simp_all
  placeQ _ := 4
  placeQ_ge2 _ := by decide
  step x _ := 1 - x
  step_inv x _ := 1 - x
  step_left_inv x _ := by fin_cases x <;> decide
  exists_drop x hx := by
    refine ⟨(), ?_⟩
    fin_cases x
    · exact absurd rfl hx
    · decide

/-- Concrete `T` family supported on the unique non-identity lattice point `1 : Fin 2`. -/
noncomputable def u2T : { x : Fin 2 // x ≠ u2MoveSystem.std } → (E →L[ℂ] E) :=
  fun _ => T_pert

lemma tsum_u2T : (∑' x : { x : Fin 2 // x ≠ u2MoveSystem.std }, u2T x) = T_pert := by
  rw [tsum_eq_single ⟨1, by decide⟩]
  · rfl
  · rintro ⟨x, hx⟩ hne
    exfalso
    fin_cases x
    · exact hx rfl
    · exact hne rfl

/-- **Exact Matrix-to-Gram Identity**: `‖U_u2 y‖² = (1⁻¹ * ‖proj_e₁ e₁‖²) * Re ⟨y, (I + T) y⟩`
for every vector `y : EuclideanSpace ℂ (Fin 2)`. -/
theorem u2_exact_gram_identity (y : E) :
    ‖U_u2 y‖ ^ 2 =
      ((1 : ℝ)⁻¹ * ‖proj_e₁ e₁‖ ^ 2) *
        RCLike.re ⟪y, (ContinuousLinearMap.id ℂ E + ∑' x, u2T x) y⟫_ℂ := by
  have hp : proj_e₁ e₁ = e₁ := by rw [proj_e₁_apply, e₁_inner_self, one_smul]
  rw [hp, norm_e₁, inv_one, one_pow, mul_one, one_mul, tsum_u2T]
  rw [U_u2_spectral_action y, norm_sq_lincomb]
  have hrhs_eq :
      ⟪y, (ContinuousLinearMap.id ℂ E + T_pert) y⟫_ℂ =
        ⟪⟪e₁, y⟫_ℂ • e₁ + ⟪e₂, y⟫_ℂ • e₂,
          ((121 / 100 : ℂ) * ⟪e₁, y⟫_ℂ) • e₁ + ((3721 / 3600 : ℂ) * ⟪e₂, y⟫_ℂ) • e₂⟫_ℂ := by
    nth_rw 1 [eq_spectral_expansion y]
    rw [id_add_T_pert_spectral_action y]
  rw [hrhs_eq, inner_lincomb]
  have hre : ∀ (α : ℝ) (c : ℂ), (star c * ((α : ℂ) * c)).re = α * ‖c‖ ^ 2 := by
    intro α c
    rw [show star c * ((α : ℂ) * c) = (α : ℂ) * (star c * c) by ring]
    have hsc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rfl
    rw [hsc]
    norm_cast
  have h11 : ‖(11 / 10 : ℂ) * ⟪e₁, y⟫_ℂ‖ ^ 2 = (121 / 100 : ℝ) * ‖⟪e₁, y⟫_ℂ‖ ^ 2 := by
    rw [norm_mul, mul_pow]; norm_num
  have h61 : ‖(61 / 60 : ℂ) * ⟪e₂, y⟫_ℂ‖ ^ 2 = (3721 / 3600 : ℝ) * ‖⟪e₂, y⟫_ℂ‖ ^ 2 := by
    rw [norm_mul, mul_pow]; norm_num
  rw [h11, h61, map_add]
  have hr1 : RCLike.re (star ⟪e₁, y⟫_ℂ * ((121 / 100 : ℂ) * ⟪e₁, y⟫_ℂ)) =
      (121 / 100 : ℝ) * ‖⟪e₁, y⟫_ℂ‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using hre (121 / 100) ⟪e₁, y⟫_ℂ
  have hr2 : RCLike.re (star ⟪e₂, y⟫_ℂ * ((3721 / 3600 : ℂ) * ⟪e₂, y⟫_ℂ)) =
      (3721 / 3600 : ℝ) * ‖⟪e₂, y⟫_ℂ‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using hre (3721 / 3600) ⟪e₂, y⟫_ℂ
  rw [hr1, hr2]

/-- **Unconditional Instantiation of `LiuFirstArrowGramClosure.end_to_end_first_arrow_coercivity`**:
Closes the concrete finite-rank `U(2)` / `D = 11` Gram pairing gap and yields `‖U_u2 y‖² ≥ ½‖y‖²`
and injectivity of `U_u2`. (Global infinite-dimensional `U(m, m) / U(n)` remains open.) -/
theorem u2_first_arrow_closure_instance :
    Summable u2T ∧
    ‖∑' x, u2T x‖ ≤ (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ)) ∧
    (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ)) < 1 / 2 ∧
    0 < (1 : ℝ)⁻¹ * ‖proj_e₁ e₁‖ ^ 2 ∧
    (∀ y : E, (((1 : ℝ)⁻¹ * ‖proj_e₁ e₁‖ ^ 2) / 2) * ‖y‖ ^ 2 ≤ ‖U_u2 y‖ ^ 2) ∧
    Function.Injective U_u2 := by
  refine LiuFirstArrowGramClosure.end_to_end_first_arrow_coercivity u2MoveSystem 1 u2T
    ?_ (η := 1 / 4) (by norm_num) (by norm_num) ?_
    proj_e₁ proj_e₁_idem proj_e₁_selfadj (d_lam := 1) (by norm_num) (P := e₁) ?_
    U_u2 u2_exact_gram_identity
  · intro x
    rcases x with ⟨xv, hx⟩
    have hxv : xv = 1 := by
      fin_cases xv
      · exact absurd rfl hx
      · rfl
    have hidx : u2MoveSystem.index xv = 4 := by simp [u2MoveSystem, hxv]
    rw [hidx, pow_one]
    have hle : (‖T_pert‖₊ : ℝ≥0) ≤ (4 : ℝ≥0)⁻¹ := by
      rw [← NNReal.coe_le_coe]
      simpa [one_div] using norm_T_pert_le
    change (‖T_pert‖₊ : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0)]
    exact ENNReal.coe_le_coe.mpr hle
  · rw [tsum_eq_single () (fun a ha => absurd (Subsingleton.elim a ()) ha)]
    simp only [u2MoveSystem, pow_one]
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_natCast]
  · rw [proj_e₁_apply, e₁_inner_self, one_smul]
    intro h0
    have := congrArg norm h0
    rw [norm_e₁, norm_zero] at this
    norm_num at this

end FVLT.LiuConcreteU2
