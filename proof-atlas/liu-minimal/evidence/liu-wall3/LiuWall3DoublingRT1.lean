import LiuDoublingSeesawFinite
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Liu Wall 3 Bridges: Infinite Hilbert Doubling Series & RT1 Cyclotomic/Selmer Identities

Formalizes six sorry-free theorems extending `LiuDoublingSeesawFinite` toward Wall 3
(`arXiv:2611.38136v1`, `§34.2.2–34.2.3`, `Prop 34.1`, and `§§38.1–38.3`):

1. `geometric_word_series_lt_half`: word-length series bound `η / (1 - η) < 1 / 2` for `0 ≤ η < 1 / 3`.
2. `geometric_tail_tsum`: exact truncation tail `∑' k : ℕ, η ^ (L + k) = η ^ L / (1 - η)`.
3. `hilbert_doubling_lower_bound_and_injective`: arbitrary Hilbert-space `Prop 34.1` norm
   coercivity `(c / 2) * ‖y‖^2 ≤ ‖U y‖^2` and injectivity of `U` when `‖K - 1‖ ≤ η / (1 - η)`.
4. `adjoint_return_commutes_of_equivariance`: `§34.2.3` equivariance `R_h (a y) = χ • a (R_u y)`
   with unitary `R_h, R_u` and `‖χ‖ = 1` preserves `⟪a (R_u x), a (R_u y)⟫` and commutes
   `a_adj ∘ a` with `R_u`.
5. `cyclotomic_h_factorization`: `§38.3` ring identity
   `(1 - ζ) * ∑ i ∈ Finset.range h, ((h - 1 - i : ℕ) : R) * ζ ^ i = (h : R)` when `∑ ζ^i = 0`.
6. `selmer_normalized_length_invariant`: `§38.2` ramification-normalized Selmer length bound.

Prepared for `saphir` (Vision seat). Zero `sorry`; zero RH/GRH assumptions.
-/

open scoped BigOperators InnerProductSpace

namespace LiuWall3

/-- `§34.2.2`: For step weight sum `0 ≤ η < 1/3`, the convergent word-length geometric series
`η / (1 - η)` is strictly below `1 / 2`. -/
theorem geometric_word_series_lt_half {η : ℝ} (_hη0 : 0 ≤ η) (hη : η < 1 / 3) :
    η / (1 - η) < 1 / 2 := by
  have hden : 0 < 1 - η := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- `§34.2.2`: Exact geometric truncation tail for word-length cutoff `L`. -/
theorem geometric_tail_tsum {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (L : ℕ) :
    (∑' k : ℕ, η ^ (L + k)) = η ^ L / (1 - η) := by
  have hpow : (fun k : ℕ => η ^ (L + k)) = (fun k : ℕ => η ^ L * η ^ k) := by
    ext k
    exact pow_add η L k
  rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hη0 hη1, ← div_eq_mul_inv]

/-- `Prop 34.1` (Hilbert-space version): On any complex inner product space `E`, if
`‖U y‖^2 = c * re ⟪y, K y⟫_ℂ` with `c > 0` and `‖K - 1‖ ≤ η / (1 - η)` for `0 ≤ η < 1/3`,
then `(c / 2) * ‖y‖^2 ≤ ‖U y‖^2` and `U` is injective. -/
theorem hilbert_doubling_lower_bound_and_injective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U K : E →L[ℂ] E) (c η : ℝ)
    (hc : 0 < c) (hη0 : 0 ≤ η) (hη : η < 1 / 3)
    (hK : ‖K - ContinuousLinearMap.id ℂ E‖ ≤ η / (1 - η))
    (hgram : ∀ y : E, ‖U y‖ ^ 2 = c * RCLike.re ⟪y, K y⟫_ℂ) :
    (∀ y : E, (c / 2) * ‖y‖ ^ 2 ≤ ‖U y‖ ^ 2) ∧ Function.Injective U := by
  have hlt : η / (1 - η) < 1 / 2 := geometric_word_series_lt_half hη0 hη
  have hnorm_half : ‖K - ContinuousLinearMap.id ℂ E‖ ≤ 1 / 2 := hK.trans hlt.le
  have hquad : ∀ y : E, (c / 2) * ‖y‖ ^ 2 ≤ ‖U y‖ ^ 2 := by
    intro y
    have hcs : |RCLike.re ⟪y, (K - ContinuousLinearMap.id ℂ E) y⟫_ℂ| ≤
        ‖y‖ * ‖(K - ContinuousLinearMap.id ℂ E) y‖ :=
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm y _)
    have hop : ‖(K - ContinuousLinearMap.id ℂ E) y‖ ≤ ‖K - ContinuousLinearMap.id ℂ E‖ * ‖y‖ :=
      (K - ContinuousLinearMap.id ℂ E).le_opNorm y
    have herr : |RCLike.re ⟪y, (K - ContinuousLinearMap.id ℂ E) y⟫_ℂ| ≤ (1 / 2) * ‖y‖ ^ 2 := by
      calc
        |RCLike.re ⟪y, (K - ContinuousLinearMap.id ℂ E) y⟫_ℂ|
            ≤ ‖y‖ * (‖K - ContinuousLinearMap.id ℂ E‖ * ‖y‖) :=
              hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg y))
        _ = ‖K - ContinuousLinearMap.id ℂ E‖ * ‖y‖ ^ 2 := by ring
        _ ≤ (1 / 2) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm_half (sq_nonneg _)
    have hsplit : RCLike.re ⟪y, K y⟫_ℂ = ‖y‖ ^ 2 + RCLike.re ⟪y, (K - ContinuousLinearMap.id ℂ E) y⟫_ℂ := by
      have hid : K y = y + (K - ContinuousLinearMap.id ℂ E) y := by simp
      rw [hid, inner_add_right, map_add]
      have hself : RCLike.re ⟪y, y⟫_ℂ = ‖y‖ ^ 2 := by
        simp [← Complex.ofReal_pow]
      linarith
    have hlow : (1 / 2) * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, K y⟫_ℂ := by
      have hneg := (abs_le.mp herr).1
      linarith
    rw [hgram y]
    calc
      (c / 2) * ‖y‖ ^ 2 = c * ((1 / 2) * ‖y‖ ^ 2) := by ring
      _ ≤ c * RCLike.re ⟪y, K y⟫_ℂ := mul_le_mul_of_nonneg_left hlow hc.le
  refine ⟨hquad, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hle : (c / 2) * ‖y‖ ^ 2 ≤ 0 := by
    have h := hquad y
    rw [hy, norm_zero] at h
    simpa using h
  by_contra hne
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hne
  have hc2 : 0 < c / 2 := by linarith
  have hpos : 0 < (c / 2) * ‖y‖ ^ 2 := by positivity
  linarith

/-- `§34.2.3`: Equivariance `R_h (a y) = χ • a (R_u y)` with isometric `R_h`, unitary `R_u`, and
`‖χ‖ = 1` preserves `⟪a x, a y⟫` under `R_u` and makes `a_adj ∘ a` commute with `R_u`. -/
theorem adjoint_return_commutes_of_equivariance
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (a : E₁ →L[ℂ] E₂) (a_adj : E₂ →L[ℂ] E₁)
    (R_u R_u_inv : E₁ →L[ℂ] E₁) (R_h : E₂ →L[ℂ] E₂) (χ : ℂ)
    (hχ : ‖χ‖ = 1)
    (hRh_iso : ∀ z w : E₂, ⟪R_h z, R_h w⟫_ℂ = ⟪z, w⟫_ℂ)
    (hRu_adj : ∀ x z : E₁, ⟪R_u x, z⟫_ℂ = ⟪x, R_u_inv z⟫_ℂ)
    (hRu_inv_l : ∀ x : E₁, R_u (R_u_inv x) = x)
    (hadj : ∀ x : E₁, ∀ z : E₂, ⟪a x, z⟫_ℂ = ⟪x, a_adj z⟫_ℂ)
    (heq : ∀ y : E₁, R_h (a y) = χ • a (R_u y)) :
    (∀ x y : E₁, ⟪a (R_u x), a (R_u y)⟫_ℂ = ⟪a x, a y⟫_ℂ) ∧
    (∀ y : E₁, a_adj (a (R_u y)) = R_u (a_adj (a y))) := by
  have hinner : ∀ x y : E₁, ⟪a (R_u x), a (R_u y)⟫_ℂ = ⟪a x, a y⟫_ℂ := by
    intro x y
    have hmul : starRingEnd ℂ χ * χ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ]
      norm_num
    calc
      ⟪a (R_u x), a (R_u y)⟫_ℂ
          = (starRingEnd ℂ χ * χ) * ⟪a (R_u x), a (R_u y)⟫_ℂ := by rw [hmul, one_mul]
      _ = ⟪χ • a (R_u x), χ • a (R_u y)⟫_ℂ := by
            rw [inner_smul_left, inner_smul_right]; ring
      _ = ⟪R_h (a x), R_h (a y)⟫_ℂ := by rw [← heq x, ← heq y]
      _ = ⟪a x, a y⟫_ℂ := hRh_iso (a x) (a y)
  refine ⟨hinner, ?_⟩
  intro y
  apply ext_inner_left ℂ
  intro w
  have hRu_conj : ⟪R_u_inv w, a_adj (a y)⟫_ℂ = ⟪w, R_u (a_adj (a y))⟫_ℂ := by
    calc
      ⟪R_u_inv w, a_adj (a y)⟫_ℂ
          = starRingEnd ℂ ⟪a_adj (a y), R_u_inv w⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪R_u (a_adj (a y)), w⟫_ℂ := by rw [← hRu_adj (a_adj (a y)) w]
      _ = ⟪w, R_u (a_adj (a y))⟫_ℂ := inner_conj_symm _ _
  calc
    ⟪w, a_adj (a (R_u y))⟫_ℂ
        = ⟪a w, a (R_u y)⟫_ℂ := (hadj w (a (R_u y))).symm
    _ = ⟪a (R_u (R_u_inv w)), a (R_u y)⟫_ℂ := by rw [hRu_inv_l w]
    _ = ⟪a (R_u_inv w), a y⟫_ℂ := hinner (R_u_inv w) y
    _ = ⟪R_u_inv w, a_adj (a y)⟫_ℂ := hadj (R_u_inv w) (a y)
    _ = ⟪w, R_u (a_adj (a y))⟫_ℂ := hRu_conj

/-- `§38.3`: Cyclotomic valuation identity `(1 - ζ) * ∑_{i<h} (h - 1 - i) ζ^i = h`
whenever `∑_{i<h} ζ^i = 0`. -/
theorem cyclotomic_h_factorization {R : Type*} [CommRing R]
    (h : ℕ) (ζ : R) (hsum : (∑ i ∈ Finset.range h, ζ ^ i) = 0) :
    (1 - ζ) * (∑ i ∈ Finset.range h, ((h - 1 - i : ℕ) : R) * ζ ^ i) = (h : R) := by
  cases h with
  | zero => simp
  | succ n =>
    set P : R := ∑ i ∈ Finset.range (n + 1), ((n + 1 - 1 - i : ℕ) : R) * ζ ^ i
    have hP_def : P = ∑ i ∈ Finset.range (n + 1), ((n - i : ℕ) : R) * ζ ^ i := by
      simp only [P, Nat.add_sub_cancel]
    have hP_split : P = (n : R) + ∑ j ∈ Finset.range n, ((n - (j + 1) : ℕ) : R) * ζ ^ (j + 1) := by
      rw [hP_def, Finset.sum_range_succ']
      simp [add_comm]
    have hZP : ζ * P = ∑ j ∈ Finset.range n, ((n - j : ℕ) : R) * ζ ^ (j + 1) := by
      rw [hP_def, Finset.mul_sum, Finset.sum_range_succ]
      have hlast : ζ * (((n - n : ℕ) : R) * ζ ^ n) = 0 := by simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      ring
    have hdiff : (1 - ζ) * P = (n : R) - ∑ j ∈ Finset.range n, ζ ^ (j + 1) := by
      rw [sub_mul, one_mul]
      nth_rw 1 [hP_split]
      rw [hZP]
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      have hterms : (∑ j ∈ Finset.range n, (((n - (j + 1) : ℕ) : R) * ζ ^ (j + 1) - ((n - j : ℕ) : R) * ζ ^ (j + 1))) =
          -∑ j ∈ Finset.range n, ζ ^ (j + 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < n := Finset.mem_range.mp hj
        have hstep : n - j = (n - (j + 1)) + 1 := by omega
        rw [hstep, Nat.cast_add, Nat.cast_one]
        ring
      rw [hterms, sub_eq_add_neg]
    have hgeom : (∑ j ∈ Finset.range n, ζ ^ (j + 1)) = -1 := by
      rw [Finset.sum_range_succ'] at hsum
      simp only [pow_zero] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    rw [hdiff, hgeom]
    push_cast
    ring

/-- `§38.2`: Ramification-index normalized Selmer length invariance and monotonicity. -/
theorem selmer_normalized_length_invariant {L_ext L_0 e v_l : ℝ}
    (he : 0 < e) (hv : 0 < v_l) (hle : L_ext ≤ e * L_0) :
    L_ext / (e * v_l) ≤ L_0 / v_l := by
  have hev : 0 < e * v_l := mul_pos he hv
  calc
    L_ext / (e * v_l) ≤ (e * L_0) / (e * v_l) := div_le_div_of_nonneg_right hle hev.le
    _ = L_0 / v_l := mul_div_mul_left L_0 v_l he.ne'

end LiuWall3
