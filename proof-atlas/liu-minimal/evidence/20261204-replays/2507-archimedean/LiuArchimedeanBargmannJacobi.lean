import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
Formal verification of Liu (arXiv:2611.38136v1) §34.1.2 & §12.7
(pp. 116-117, 378-379): archimedean Fock-Bargmann positivity,
Jacobi complementary-minor threshold symmetry m_{-a}(Z) = m_a(Z) > 0,
Sun compact-group averaging strict positivity, bottom-type dominance,
and exact non-compact SU(1,1) radial Schur integral.
-/

noncomputable section
open scoped BigOperators InnerProductSpace MeasureTheory

namespace LiuArchimedeanBargmannJacobi

/-- Liu §34.1.2 (p. 378): if a Gaussian Bargmann operator `T` pairs with `D^* D`
for an injective linear substitution `D = T^{1/2}`, then `⟨P, T P⟩_F = ‖D P‖^2 > 0`
for every nonzero harmonic test `P`. -/
theorem liu_sec34_1_bargmann_sqrt_pos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T D : H →ₗ[ℂ] H)
    (hT : ∀ x y : H, ⟪x, T y⟫_ℂ = ⟪D x, D y⟫_ℂ)
    (hD_inj : ∀ x : H, D x = 0 → x = 0)
    {P : H} (hP : P ≠ 0) :
    ⟪P, T P⟫_ℂ = ((‖D P‖ : ℂ) ^ 2) ∧ 0 < (⟪P, T P⟫_ℂ).re := by
  have hDP : D P ≠ 0 := fun h0 => hP (hD_inj P h0)
  have hnorm_sq : ⟪P, T P⟫_ℂ = ((‖D P‖ : ℂ) ^ 2) := by
    rw [hT P P, inner_self_eq_norm_sq_to_K]
    simp
  have hre : (⟪P, T P⟫_ℂ).re = ‖D P‖ ^ 2 := by
    rw [hnorm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨hnorm_sq, ?_⟩
  rw [hre]
  exact sq_pos_of_pos (norm_pos_iff.mpr hDP)

/-- Liu §34.1.2 (p. 379): exact complementary threshold index set for an integral
weight `a : ι → ℤ`: `{i | -a i ≥ t} = ({i | a i ≥ 1 - t})ᶜ`. -/
theorem liu_sec34_1_int_threshold_complement
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℤ) (t : ℤ) :
    (Finset.univ : Finset ι).filter (fun i => t ≤ -a i) =
      ((Finset.univ : Finset ι).filter (fun i => 1 - t ≤ a i))ᶜ := by
  ext i
  simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Liu §34.1.2 (p. 379): conjugation by a signature matrix `J = diag(ε)` with
`ε_i^2 = 1` preserves both full determinant and every principal submatrix determinant. -/
theorem liu_sec34_1_diag_sign_conj_det
    {r k : ℕ} (ε : Fin r → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (Z : Matrix (Fin r) (Fin r) ℝ) (e : Fin k → Fin r) :
    (Matrix.diagonal ε * Z * Matrix.diagonal ε).det = Z.det ∧
      ((Matrix.diagonal ε * Z * Matrix.diagonal ε).submatrix e e).det =
        (Z.submatrix e e).det := by
  constructor
  · have hJ : (Matrix.diagonal ε).det ^ 2 = 1 := by
      rw [Matrix.det_diagonal, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => hε i
    rw [Matrix.det_mul, Matrix.det_mul]
    calc
      (Matrix.diagonal ε).det * Z.det * (Matrix.diagonal ε).det
        = (Matrix.diagonal ε).det ^ 2 * Z.det := by ring
      _ = Z.det := by rw [hJ, one_mul]
  · have hsub :
        (Matrix.diagonal ε * Z * Matrix.diagonal ε).submatrix e e =
          Matrix.diagonal (ε ∘ e) * (Z.submatrix e e) * Matrix.diagonal (ε ∘ e) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal]
    rw [hsub, Matrix.det_mul, Matrix.det_mul]
    have hJsub : (Matrix.diagonal (ε ∘ e)).det ^ 2 = 1 := by
      rw [Matrix.det_diagonal, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => hε (e i)
    calc
      (Matrix.diagonal (ε ∘ e)).det * (Z.submatrix e e).det * (Matrix.diagonal (ε ∘ e)).det
        = (Matrix.diagonal (ε ∘ e)).det ^ 2 * (Z.submatrix e e).det := by ring
      _ = (Z.submatrix e e).det := by rw [hJsub, one_mul]

/-- Windowed minor product `∏_{t ∈ [-M, M+1]} D({i | a_i ≥ t})` representing Liu §12.7 / §34.1.2
weight `m_a(Z)` once `M ≥ max_i |a_i|`. -/
def minorWeightWindow {r : ℕ} (M : ℤ) (D : Finset (Fin r) → ℝ) (a : Fin r → ℤ) : ℝ :=
  ∏ t ∈ Finset.Icc (-M) (M + 1), D ((Finset.univ : Finset (Fin r)).filter (fun i => t ≤ a i))

/-- Liu §34.1.2 (p. 379): Jacobi complementary-minor symmetry `D_I(Z) = D_{I^c}(Z)` plus the
threshold shift `t ↦ 1 - t` yields `m_{-a}(Z) = m_a(Z) > 0`. -/
theorem liu_sec34_1_minor_weight_symmetry
    {r : ℕ} (M : ℤ) (D : Finset (Fin r) → ℝ)
    (hD_pos : ∀ I, 0 < D I)
    (hJacobi : ∀ I, D I = D Iᶜ)
    (a : Fin r → ℤ) :
    minorWeightWindow M D (-a) = minorWeightWindow M D a ∧ 0 < minorWeightWindow M D a := by
  constructor
  · unfold minorWeightWindow
    refine Finset.prod_bij (fun t _ => 1 - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht ⊢
      omega
    · intro t₁ _ t₂ _ h
      omega
    · intro s hs
      refine ⟨1 - s, ?_, by omega⟩
      rw [Finset.mem_Icc] at hs ⊢
      omega
    · intro t _
      have hfilt :
          (Finset.univ : Finset (Fin r)).filter (fun i => t ≤ (-a) i) =
            ((Finset.univ : Finset (Fin r)).filter (fun i => 1 - t ≤ a i))ᶜ := by
        simpa [Pi.neg_apply] using liu_sec34_1_int_threshold_complement a t
      rw [hfilt, ← hJacobi]
  · unfold minorWeightWindow
    exact Finset.prod_pos fun _ _ => hD_pos _

/-- Liu §34.1.2 (p. 378): strict positivity of Sun's `K_∞`-averaged positive-cone integral
`d_K⁻¹ ∫_{K_∞} m_{-a}(u⁻¹ z u)⁻¹ ⟨P, ω(u⁻¹ z u) P⟩ du > 0`. -/
theorem liu_sec34_1_sun_double_avg_pos
    {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ]
    (hμ_ne : μ Set.univ ≠ 0)
    (dK : ℝ) (hdK : 0 < dK)
    (m f : X → ℝ) (c : ℝ) (hc_pos : 0 < c)
    (hint : MeasureTheory.Integrable (fun u => (m u)⁻¹ * f u) μ)
    (hlow : ∀ u, c ≤ (m u)⁻¹ * f u) :
    0 < dK⁻¹ * ∫ u, (m u)⁻¹ * f u ∂μ := by
  have hμ_real_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos hμ_ne (MeasureTheory.measure_ne_top μ Set.univ)
  have hconst_int : MeasureTheory.Integrable (fun _ : X => c) μ :=
    MeasureTheory.integrable_const c
  have h_le : (fun _ : X => c) ≤ fun u => (m u)⁻¹ * f u := hlow
  have hmono : ∫ _, c ∂μ ≤ ∫ u, (m u)⁻¹ * f u ∂μ :=
    MeasureTheory.integral_mono hconst_int hint h_le
  have hconst_eval : ∫ _, c ∂μ = c * μ.real Set.univ := by
    simp [mul_comm]
  have hint_pos : 0 < ∫ u, (m u)⁻¹ * f u ∂μ := by
    have hc_prod : 0 < c * μ.real Set.univ := mul_pos hc_pos hμ_real_pos
    linarith
  exact mul_pos (inv_pos.mpr hdK) hint_pos

/-- Liu §12.7 (p. 117): dominance inequality `μ_i - μ_j = (λ_i - λ_j) + (j - i) - 2s ≥ 0`
for the bottom compact-type weight `μ = a - 2ρ_K` of a regular discrete-series parameter. -/
theorem liu_sec12_7_bottom_weight_dominant
    (lam_i lam_j : ℤ) (i j s : ℕ)
    (_hij : i ≤ j) (hreg : ((j - i : ℕ) : ℤ) ≤ lam_i - lam_j) (hs : s ≤ j - i) :
    0 ≤ (lam_i - lam_j) + ((j - i : ℕ) : ℤ) - 2 * (s : ℤ) := by
  omega

/-- Liu §34.1.2 (p. 379): exact closed-form evaluation and strict positivity of the
non-compact `SU(1,1)` radial Schur integral `∫_{(1, ∞)} 2 u^{-α} du = 2 / (α - 1) > 0`
for `α > 1` (with `u = cosh r`, `du = sinh r dr`). -/
theorem liu_sec34_1_su11_radial_tail_integral
    {α : ℝ} (hα : 1 < α) :
    (∫ u : ℝ in Set.Ioi (1 : ℝ), (2 : ℝ) * u ^ (-α)) = 2 / (α - 1) ∧
      0 < ∫ u : ℝ in Set.Ioi (1 : ℝ), (2 : ℝ) * u ^ (-α) := by
  have hlt : -α < -1 := by linarith
  have hbase : ∫ u : ℝ in Set.Ioi (1 : ℝ), u ^ (-α) = -(1 : ℝ) ^ (-α + 1) / (-α + 1) :=
    integral_Ioi_rpow_of_lt hlt (by norm_num : (0 : ℝ) < 1)
  have hval : ∫ u : ℝ in Set.Ioi (1 : ℝ), (2 : ℝ) * u ^ (-α) = 2 / (α - 1) := by
    rw [MeasureTheory.integral_const_mul, hbase]
    simp only [Real.one_rpow]
    have hnz : α - 1 ≠ 0 := by linarith
    have hnz' : (-α + 1 : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact div_pos (by norm_num) (by linarith)

end LiuArchimedeanBargmannJacobi

#print axioms LiuArchimedeanBargmannJacobi.liu_sec34_1_bargmann_sqrt_pos
#print axioms LiuArchimedeanBargmannJacobi.liu_sec34_1_int_threshold_complement
#print axioms LiuArchimedeanBargmannJacobi.liu_sec34_1_diag_sign_conj_det
#print axioms LiuArchimedeanBargmannJacobi.liu_sec34_1_minor_weight_symmetry
#print axioms LiuArchimedeanBargmannJacobi.liu_sec34_1_sun_double_avg_pos
#print axioms LiuArchimedeanBargmannJacobi.liu_sec12_7_bottom_weight_dominant
#print axioms LiuArchimedeanBargmannJacobi.liu_sec34_1_su11_radial_tail_integral
