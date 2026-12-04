import LiuIntegralRigidity
import LiuWittReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Liu §14.1: the last nonzero top coordinate survives the unipotent move.
The Bessel length controls its size after that move. -/

noncomputable section

open scoped NumberField BigOperators

namespace LiuPetersson

/-- The archimedean data on a normalized top flag. The ambient coordinate
probes have norm at most one, and every Bessel move is upper unitriangular
on the top flag. -/
structure TopFlag (ρ : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  Move : Type
  identity : Move
  move : Move → V →L[ℂ] V
  basis : Fin ρ → V
  read : Fin ρ → V →L[ℂ] ℂ
  read_norm : ∀ i, ‖read i‖ ≤ 1
  lower_zero : ∀ u i j, j < i → read i (move u (basis j)) = 0
  diagonal_one : ∀ u i, read i (move u (basis i)) = 1

/-- Coordinate realization of the flag in the signed Euclidean chart.
The norm of an individual readout is bounded by the Euclidean norm. -/
def TopFlag.ofEuclidean {ι U : Type} [Fintype ι] [DecidableEq ι] {ρ : ℕ}
    (index : Fin ρ ↪ ι) (identity : U)
    (move : U → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hlower : ∀ u i j, j < i →
      (move u (PiLp.single 2 (index j) (1 : ℂ))) (index i) = 0)
    (hdiag : ∀ u i, (move u (PiLp.single 2 (index i) (1 : ℂ))) (index i) = 1) :
    TopFlag ρ (EuclideanSpace ℂ ι) where
  Move := U
  identity := identity
  move := move
  basis := fun j ↦ PiLp.single 2 (index j) 1
  read := fun i ↦ PiLp.proj 2 (fun _ : ι ↦ ℂ) (index i)
  read_norm := fun i ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using PiLp.norm_apply_le x (index i)
  lower_zero := hlower
  diagonal_one := hdiag

variable {ρ : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The Bessel length from §12.4 includes `+1`, so an upper bound on the
infimum gives a strict operator-norm bound for some representative. -/
def TopFlag.length (T : TopFlag ρ V) (y : V →L[ℂ] V) : ℝ :=
  sInf (Set.range fun u : T.Move ↦ ‖(T.move u).comp y‖ + 1)

theorem TopFlag.exists_reduced (T : TopFlag ρ V) (y : V →L[ℂ] V)
    {H : ℝ} (h : T.length y ≤ H) : ∃ u, ‖(T.move u).comp y‖ < H := by
  have hne : (Set.range fun u : T.Move ↦ ‖(T.move u).comp y‖ + 1).Nonempty :=
    ⟨_, T.identity, rfl⟩
  have hlt : T.length y < H + 1 := by linarith
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨u, by linarith⟩

/-- If the higher coordinates already vanish, an upper-unitriangular move
recovers the current coordinate exactly. -/
theorem TopFlag.read_after_move (T : TopFlag ρ V) (u : T.Move)
    (a : Fin ρ → ℂ) (i : Fin ρ) (hupper : ∀ j, i < j → a j = 0) :
    T.read i (T.move u (∑ j, a j • T.basis j)) = a i := by
  simp only [map_sum, map_smul]
  rw [Finset.sum_eq_single i]
  · simp [T.diagonal_one]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · simp [T.lower_zero u i j h]
    · simp [hupper j h]
  · simp

/-- Each local length is bounded by the whole product height, since every
other factor in the height product is at least one. -/
theorem local_length_of_product_height {S : Type*} [Fintype S]
    (ell : S → ℝ) {D R : ℝ} (hD : 0 < D)
    (hheight : (∏ v, max 1 (ell v / D)) ≤ R) (v : S) : ell v ≤ D * R := by
  classical
  have hfactor : max 1 (ell v / D) ≤ ∏ q, max 1 (ell q / D) := by
    rw [← Finset.prod_erase_mul Finset.univ (fun q ↦ max 1 (ell q / D)) (Finset.mem_univ v)]
    have hprod : 1 ≤ ∏ q ∈ Finset.univ.erase v, max 1 (ell q / D) :=
      Finset.one_le_prod₀ fun i _ ↦ le_max_left 1 (ell i / D)
    simpa using mul_le_mul_of_nonneg_right hprod
      (zero_le_one.trans (le_max_left 1 (ell v / D)))
  have hdiv : ell v / D ≤ R := (le_max_right _ _).trans (hfactor.trans hheight)
  simpa only [mul_comm] using (div_le_iff₀ hD).mp hdiv

/-- An integral top vector is zero when the normalized column difference
is small at every complex embedding. Only its last nonzero coordinate
needs to be tested. -/
theorem integral_top_zero_of_bessel_length {E : Type*} [Field E] [NumberField E]
    (a : Fin ρ → 𝓞 E) (T : (E →ₐ[ℚ] ℂ) → TopFlag ρ V)
    (y : (E →ₐ[ℚ] ℂ) → V →L[ℂ] V) (d : (E →ₐ[ℚ] ℂ) → V)
    (scale : (E →ₐ[ℚ] ℂ) → Fin ρ → ℂ) {S H ε : ℝ}
    (hS : 0 ≤ S) (hH : 0 ≤ H) (hsmall : S * H * ε < 1)
    (hscale : ∀ σ i, 1 ≤ S * ‖scale σ i‖)
    (hlen : ∀ σ, (T σ).length (y σ) ≤ H) (hd : ∀ σ, ‖d σ‖ ≤ ε)
    (hrepr : ∀ σ, y σ (d σ) = ∑ j, (scale σ j * σ (a j : E)) • (T σ).basis j) :
    a = 0 := by
  classical
  by_contra hne
  have hnonzero : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let support := Finset.univ.filter fun i ↦ a i ≠ 0
  have hs : support.Nonempty := by
    obtain ⟨i, hi⟩ := hnonzero
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := support.max' hs
  have hi : a i ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem support hs)).2
  have hlater (j : Fin ρ) (hij : i < j) : a j = 0 := by
    by_contra h
    have hj : j ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact (not_le_of_gt hij) (Finset.le_max' _ _ hj)
  apply hi
  apply ringOfIntegers_eq_zero_of_all_embeddings_lt_one
  intro σ
  obtain ⟨u, hu⟩ := (T σ).exists_reduced (y σ) (hlen σ)
  have hread : (T σ).read i (((T σ).move u).comp (y σ) (d σ)) =
      scale σ i * σ (a i : E) := by
    rw [ContinuousLinearMap.comp_apply, hrepr σ]
    apply (T σ).read_after_move u
    intro j hj
    simp [hlater j hj]
  have hop : ‖((T σ).move u).comp (y σ) (d σ)‖ ≤ H * ε := by
    exact (((T σ).move u).comp (y σ)).le_opNorm _ |>.trans
      (mul_le_mul hu.le (hd σ) (norm_nonneg _) hH)
  have hscaled : ‖scale σ i * σ (a i : E)‖ ≤ H * ε := by
    rw [← hread]
    exact ((T σ).read i).le_opNorm _ |>.trans
      (by simpa using mul_le_mul ((T σ).read_norm i) hop (norm_nonneg _) zero_le_one)
  calc
    ‖σ (a i : E)‖ ≤ (S * ‖scale σ i‖) * ‖σ (a i : E)‖ := by
      simpa using mul_le_mul_of_nonneg_right (hscale σ i) (norm_nonneg (σ (a i : E)))
    _ = S * ‖scale σ i * σ (a i : E)‖ := by rw [norm_mul, mul_assoc]
    _ ≤ S * H * ε := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hscaled hS
    _ < 1 := hsmall

/-- Liu's power scales are already strict at the `(N B_R)⁻¹` distance.
We use the Bessel length bound `b^(6n) R`, which is enough for the move. -/
theorem liu_top_scale_small {b R N ε : ℝ} {ρ n : ℕ}
    (hb : 2 ≤ b) (hR : 1 ≤ R) (hN : 1 ≤ N) (hρ : ρ ≤ n)
    (hε : 0 ≤ ε) (hclose : ε < (N * (b ^ (37 * n) * R))⁻¹) :
    b ^ (23 * ρ) * (b ^ (6 * n) * R) * ε < 1 := by
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hpow : b ^ (23 * ρ) * b ^ (6 * n) ≤ b ^ (37 * n) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ hb1
    omega
  have hBR : 0 < b ^ (37 * n) * R := by positivity
  have hNBR : 0 < N * (b ^ (37 * n) * R) := by positivity
  have hstrict := mul_lt_mul_of_pos_left hclose hNBR
  rw [mul_inv_cancel₀ hNBR.ne'] at hstrict
  have hbound : b ^ (23 * ρ) * (b ^ (6 * n) * R) ≤ N * (b ^ (37 * n) * R) := by
    rw [← mul_assoc]
    calc
      _ ≤ b ^ (37 * n) * R := mul_le_mul_of_nonneg_right hpow (by linarith)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hN hBR.le
  exact (mul_le_mul_of_nonneg_right hbound hε).trans_lt hstrict

/-- The common factor `1 / √N` in the marked column scales cancels. Any
ratio `κ^q / κ^p` with `p ≤ ρ` has reciprocal modulus at most `b^(23ρ)`. -/
theorem liu_top_scale_ratio {b : ℝ} {κ : ℂ} {p q ρ : ℕ}
    (hb : 1 ≤ b) (hκ₁ : 1 ≤ ‖κ‖) (hκ₂ : ‖κ‖ ≤ b ^ 23) (hp : p ≤ ρ) :
    1 ≤ b ^ (23 * ρ) * ‖κ ^ q / κ ^ p‖ := by
  have hκ : 0 < ‖κ‖ := lt_of_lt_of_le zero_lt_one hκ₁
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hpow : ‖κ‖ ^ p ≤ b ^ (23 * ρ) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ hκ.le hκ₂ _).trans
      (pow_le_pow_right₀ (one_le_pow₀ hb) hp)
  simp only [norm_div, norm_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hκ _)).mpr
  rw [one_mul]
  exact hpow.trans (by
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hκ₁ : 1 ≤ ‖κ‖ ^ q)
      (pow_nonneg hb0 (23 * ρ)))

/-- Read a top-row entry of the signed chart `D⁻¹ M D`. Both marked
column scales include the common nonzero denominator from §8.3. -/
theorem signed_chart_top_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (scale : ι → ℂ) (i j : ι) {κ den : ℂ}
    (hκ : κ ≠ 0) (hden : den ≠ 0) {p q : ℕ}
    (hi : scale i = κ ^ p / den) (hj : scale j = κ ^ q / den) :
    (Matrix.diagonal (fun k ↦ (scale k)⁻¹) * M * Matrix.diagonal scale) i j =
      (κ ^ q / κ ^ p) * M i j := by
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hi, hj]
  field_simp

/-- The §14.1 readout, definite-block argument, and top-covector argument
for one column on the same CM datum. The normalized transported difference
is represented by `hrepr`, using the signed basis scales. -/
theorem liu_marked_column_fixed {E K : Type*} [Field E] [NumberField E]
    [NumberField.IsCMField E] [Fintype K]
    (w f : LiuWitt.Coordinates E (Fin ρ) K) (a : Fin ρ → 𝓞 E)
    (ha : ∀ i, (a i : E) = (LiuWitt.difference w f).top i)
    (hfd : f.dual = 0) (hfm : f.middle = 0)
    {b R N ε : ℝ} {n : ℕ} (hb : 2 ≤ b) (hR : 1 ≤ R) (hN : 1 ≤ N) (hρ : ρ ≤ n)
    (hε : 0 ≤ ε) (hclose : ε < (N * (b ^ (37 * n) * R))⁻¹)
    (Nrat : E) (hNrat : Nrat ≠ 0)
    (hmarked : ∀ i, LiuWitt.pairing Nrat (LiuWitt.topVector i) w =
      LiuWitt.pairing Nrat (LiuWitt.topVector i) f)
    (hz : LiuWitt.pairing Nrat LiuWitt.zVector w = LiuWitt.pairing Nrat LiuWitt.zVector f)
    (hnorm : LiuWitt.pairing Nrat w w = LiuWitt.pairing Nrat f f)
    (T : (E →ₐ[ℚ] ℂ) → TopFlag ρ V) (y : (E →ₐ[ℚ] ℂ) → V →L[ℂ] V)
    (d : (E →ₐ[ℚ] ℂ) → V) (κ : (E →ₐ[ℚ] ℂ) → ℂ)
    (p : Fin ρ → ℕ) (q : ℕ) (hp : ∀ i, p i ≤ ρ)
    (hκ₁ : ∀ σ, 1 ≤ ‖κ σ‖) (hκ₂ : ∀ σ, ‖κ σ‖ ≤ b ^ 23)
    (hlen : ∀ σ, (T σ).length (y σ) ≤ b ^ (6 * n) * R) (hd : ∀ σ, ‖d σ‖ ≤ ε)
    (hrepr : ∀ σ, y σ (d σ) =
      ∑ j, ((κ σ ^ q / κ σ ^ p j) * σ (a j : E)) • (T σ).basis j) : w = f := by
  have ⟨hdual, hzr, hmid⟩ := LiuWitt.column_difference_in_top_cm
    Nrat hNrat w f hfd hfm hmarked hz hnorm
  have hall := integral_top_zero_of_bessel_length a T y d (fun σ j ↦ κ σ ^ q / κ σ ^ p j)
    (S := b ^ (23 * ρ)) (H := b ^ (6 * n) * R) (by positivity) (by positivity)
    (liu_top_scale_small hb hR hN hρ hε hclose)
    (fun σ i ↦ liu_top_scale_ratio (by linarith) (hκ₁ σ) (hκ₂ σ) (hp i)) hlen hd hrepr
  apply LiuWitt.Coordinates.ext
  · funext i
    apply sub_eq_zero.mp
    change (LiuWitt.difference w f).top i = 0
    exact (ha i).symm.trans (by simp [congrFun hall i])
  · exact sub_eq_zero.mp hmid
  · exact sub_eq_zero.mp hzr
  · exact sub_eq_zero.mp hdual

end LiuPetersson

#print axioms LiuPetersson.TopFlag.exists_reduced
#print axioms LiuPetersson.TopFlag.ofEuclidean
#print axioms LiuPetersson.TopFlag.read_after_move
#print axioms LiuPetersson.local_length_of_product_height
#print axioms LiuPetersson.integral_top_zero_of_bessel_length
#print axioms LiuPetersson.liu_top_scale_small
#print axioms LiuPetersson.liu_top_scale_ratio
#print axioms LiuPetersson.signed_chart_top_entry
#print axioms LiuPetersson.liu_marked_column_fixed
