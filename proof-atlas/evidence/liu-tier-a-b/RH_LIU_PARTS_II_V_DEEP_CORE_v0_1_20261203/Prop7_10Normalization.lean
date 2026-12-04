import Prop22_1Bridge

/-!
# Liu Proposition 7.10: Common Clearing Scalar Normalization `c_B` and `Prop 22.1` Construction

Formalizes `Baiying Liu, arXiv:2611.38136v1, Proposition 7.10 (pp. 57–58)` cleanly without
RH or GRH assumptions:

1. `cB F g_p e_p := ∏ p ∈ F, (p : ℝ) ^ (-(Int.floor (g_p p - e_p p) : ℤ))` is strictly positive
   on positive prime sets `F`.
2. `prop7_10_gauge_cleared`: multiplying gauges by `c_B` shifts each exponent at `p ∈ F` by
   `⌊g_p - e_p⌋`, making `e_p - g_p + ⌊g_p - e_p⌋ ≤ 0` (integral at every coefficient place).
3. `prop7_10_clearing_index_bound`: `Ind(y) ≤ |t| * d_X * ∑ e_p log p ≤ 2 * |t| * dim(S) * E_0`
   using §6's `d_X ≤ 2 * dim(S)`.
4. `prop7_10_log_cB_le` and `prop7_10_archimedean_norm_sq`:
   `log c_B ≤ -∑ g_p log p + E_0 + ∑ log p`, cancelling `2 ∑ g_p log p` and leaving
   `c_B^2 * exp(A - m*R + 2 ∑ g_p log p + 2 E_0 + x99) ≤ exp(A - m*R + L)`.
5. `scaledMarkedDatum` & `prop22_1_marked_input_of_prop7_10`: lifts an unscaled datum satisfying
   Prop 7.10 (1)–(2) directly to a `Prop22_1MarkedInput` on the rescaled `MarkedPeterssonDatum`,
   while preserving `MarkedNormalization`, `FirstMoment`, `MixedMoment`, and `translatedSpan`.

Prepared by `vision` (Antigravity / Gemini) for `saphir`. Zero RH or GRH assumptions.
-/

noncomputable section

namespace RHAssembly.Prop7_10

open Module LiuSpan RHAssembly RHAssembly.Prop5_1.Moments RHAssembly.Prop22_1
open scoped BigOperators

/-- Liu Proposition 7.10 common positive rational clearing scalar
`c_B = ∏ p ∈ F, p^(-⌊g_p - e_p⌋)`. -/
def cB (F : Finset ℕ) (g_p e_p : ℕ → ℝ) : ℝ :=
  ∏ p ∈ F, (p : ℝ) ^ (-(Int.floor (g_p p - e_p p) : ℤ))

theorem cB_pos (F : Finset ℕ) (hF : ∀ p ∈ F, 0 < p) (g_p e_p : ℕ → ℝ) :
    0 < cB F g_p e_p := by
  dsimp [cB]
  refine Finset.prod_pos fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hF p hp)
  positivity

/-- At each bad prime `p ∈ F`, scaling by `c_B` reduces the `p`-adic gauge by `-⌊g_p - e_p⌋`,
so `e_p - g_p + ⌊g_p - e_p⌋ ≤ 0` (every cleared image lies in the integral lattice). -/
theorem prop7_10_gauge_cleared (g_p e_p : ℕ → ℝ) (p : ℕ) :
    e_p p - g_p p + (Int.floor (g_p p - e_p p) : ℝ) ≤ 0 := by
  have hfl : (Int.floor (g_p p - e_p p) : ℝ) ≤ g_p p - e_p p := Int.floor_le (g_p p - e_p p)
  linarith

/-- Clearing index bound in Proposition 7.10 (`p. 58`):
from `d_X ≤ 2 * dim S` (§6) and `∑ p ∈ F, e_p log p ≤ E_0`, deduces
`card_t * d_X * (∑ p ∈ F, e_p log p) ≤ 2 * card_t * dimS * E_0`. -/
theorem prop7_10_clearing_index_bound
    {card_t d_X dimS E_0 : ℝ} {F : Finset ℕ} {e_p : ℕ → ℝ}
    (ht : 0 ≤ card_t) (hdX : 0 ≤ d_X)
    (hdim : d_X ≤ 2 * dimS)
    (hsum_nn : 0 ≤ ∑ p ∈ F, e_p p * Real.log (p : ℝ))
    (hsum : (∑ p ∈ F, e_p p * Real.log (p : ℝ)) ≤ E_0) :
    card_t * d_X * (∑ p ∈ F, e_p p * Real.log (p : ℝ)) ≤ 2 * card_t * dimS * E_0 := by
  have hE0 : 0 ≤ E_0 := hsum_nn.trans hsum
  calc
    card_t * d_X * (∑ p ∈ F, e_p p * Real.log (p : ℝ))
        ≤ card_t * (2 * dimS) * (∑ p ∈ F, e_p p * Real.log (p : ℝ)) := by
          gcongr
    _ ≤ card_t * (2 * dimS) * E_0 := by
          have hdim_nn : 0 ≤ 2 * dimS := by linarith
          gcongr
    _ = 2 * card_t * dimS * E_0 := by ring

/-- Logarithmic bound for `c_B` in Proposition 7.10 (`p. 58`):
`log c_B ≤ -∑ p ∈ F, g_p log p + E_0 + ∑ p ∈ F, log p`. -/
theorem prop7_10_log_cB_le
    (F : Finset ℕ) (hF : ∀ p ∈ F, 1 ≤ p)
    (g_p e_p : ℕ → ℝ) {E_0 : ℝ}
    (he : (∑ p ∈ F, e_p p * Real.log (p : ℝ)) ≤ E_0) :
    Real.log (cB F g_p e_p) ≤
      -(∑ p ∈ F, g_p p * Real.log (p : ℝ)) + E_0 + ∑ p ∈ F, Real.log (p : ℝ) := by
  dsimp [cB]
  have hnz : ∀ p ∈ F, (p : ℝ) ^ (-(Int.floor (g_p p - e_p p) : ℤ)) ≠ 0 := fun p hp => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hF p hp)
    positivity
  rw [Real.log_prod hnz]
  have hterm : ∀ p ∈ F,
      Real.log ((p : ℝ) ^ (-(Int.floor (g_p p - e_p p) : ℤ))) ≤
        (-g_p p + e_p p + 1) * Real.log (p : ℝ) := by
    intro p hp
    rw [Real.log_zpow]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hF p hp
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
    have hlt : g_p p - e_p p - 1 < (Int.floor (g_p p - e_p p) : ℝ) :=
      Int.sub_one_lt_floor (g_p p - e_p p)
    have hcoef : ((-(Int.floor (g_p p - e_p p) : ℤ) : ℤ) : ℝ) ≤ -g_p p + e_p p + 1 := by
      push_cast
      linarith
    exact mul_le_mul_of_nonneg_right hcoef hlog_nn
  have hsum := Finset.sum_le_sum hterm
  have hrewrite :
      ∑ p ∈ F, (-g_p p + e_p p + 1) * Real.log (p : ℝ) =
        -(∑ p ∈ F, g_p p * Real.log (p : ℝ)) + (∑ p ∈ F, e_p p * Real.log (p : ℝ)) +
          ∑ p ∈ F, Real.log (p : ℝ) := by
    have hpt : ∀ p ∈ F,
        (-g_p p + e_p p + 1) * Real.log (p : ℝ) =
          -(g_p p * Real.log (p : ℝ)) + e_p p * Real.log (p : ℝ) + Real.log (p : ℝ) := by
      intro p _
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hrewrite] at hsum
  linarith

/-- Archimedean norm bound in Proposition 7.10 (`p. 58`):
cancels `2 * ∑ p ∈ F, g_p log p` via `c_B ^ 2` and leaves `exp(A - m * R + L)`. -/
theorem prop7_10_archimedean_norm_sq
    (F : Finset ℕ) (hF : ∀ p ∈ F, 1 ≤ p)
    (g_p e_p : ℕ → ℝ) {A_scale m R E_0 b_p x99 L : ℝ}
    (he : (∑ p ∈ F, e_p p * Real.log (p : ℝ)) ≤ E_0)
    (hFlog : (∑ p ∈ F, Real.log (p : ℝ)) ≤ b_p)
    (hL : 4 * E_0 + 2 * b_p + x99 ≤ L) :
    (cB F g_p e_p) ^ 2 *
        Real.exp (A_scale - m * R + 2 * (∑ p ∈ F, g_p p * Real.log (p : ℝ)) + 2 * E_0 + x99) ≤
      Real.exp (A_scale - m * R + L) := by
  have hcB_pos : 0 < cB F g_p e_p :=
    cB_pos F (fun p hp => lt_of_lt_of_le Nat.zero_lt_one (hF p hp)) g_p e_p
  have hlog := prop7_10_log_cB_le F hF g_p e_p he
  have hcB_sq_eq : (cB F g_p e_p) ^ 2 = Real.exp (2 * Real.log (cB F g_p e_p)) := by
    rw [show (2 : ℝ) * Real.log (cB F g_p e_p) = ((2 : ℕ) : ℝ) * Real.log (cB F g_p e_p) by norm_num,
      Real.exp_nat_mul, Real.exp_log hcB_pos]
  rw [hcB_sq_eq, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Rescales a `MarkedPeterssonDatum` by a nonzero scalar `c : ℂ` (for example `c_B` from
Proposition 7.10), keeping `ramifiedSource`, `goodSpace`, `act`, and `petersson` fixed. -/
noncomputable def scaledMarkedDatum
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    (A : MarkedPeterssonDatum G X T) (c : ℂ) (hc : c ≠ 0) :
    MarkedPeterssonDatum G X T where
  ramifiedSource := A.ramifiedSource
  goodSpace := A.goodSpace
  act := A.act
  act_one := A.act_one
  act_mul := A.act_mul
  good_invariant := A.good_invariant
  petersson := A.petersson
  normalization := c * A.normalization
  normalization_ne := mul_ne_zero hc A.normalization_ne
  marked g := c • A.marked g

theorem markedNormalization_scaledMarkedDatum
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) (c : ℂ) (hc : c ≠ 0)
    (hnorm : MarkedNormalization A) :
    MarkedNormalization (scaledMarkedDatum A c hc) := by
  intro g
  dsimp [scaledMarkedDatum, fullMap]
  rw [hnorm g, smul_smul]
  rfl

theorem firstMoment_scaledMarkedDatum
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) (c : ℂ) (hc : c ≠ 0) {b : ℝ}
    (hfirst : FirstMoment A b) :
    FirstMoment (scaledMarkedDatum A c hc) b :=
  hfirst

theorem mixedMoment_scaledMarkedDatum
    {G X T : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : MarkedPeterssonDatum G X T) (c : ℂ) (hc : c ≠ 0) {b : ℝ}
    (hmixed : MixedMoment A b) :
    MixedMoment (scaledMarkedDatum A c hc) b :=
  hmixed

theorem translatedSpan_congr_smul
    {G X V : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
    (f : G → X →ₗ[ℂ] V) (S : Submodule ℂ X) (c : ℂ) (hc : c ≠ 0) (t : Finset G) :
    translatedSpan (fun g => c • f g) S t = translatedSpan f S t := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | @insert g t _ ih =>
    simp only [translatedSpan, Finset.sup_insert] at ih ⊢
    rw [LiuSpan.map_smul_eq S (f g) hc, ih]

theorem translatedSpan_scaledMarkedDatum_eq
    {G X T : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    (A : MarkedPeterssonDatum G X T) (c : ℂ) (hc : c ≠ 0) (t : Finset G) :
    translatedSpan (scaledMarkedDatum A c hc).marked A.ramifiedSource t =
      translatedSpan A.marked A.ramifiedSource t :=
  translatedSpan_congr_smul A.marked A.ramifiedSource c hc t

/-- **Proposition 7.10 -> Proposition 22.1 Bridge Construction:**
Given an unscaled `MarkedPeterssonDatum` satisfying Proposition 7.10's unscaled norm and
clearing estimates, scaling by `c_B` yields both `Prop22_1MarkedInput` and a `MarkedPeterssonDatum`
preserving `MarkedNormalization`, `FirstMoment`, `MixedMoment`, and `translatedSpan`. -/
noncomputable def prop22_1_marked_input_of_prop7_10
    {G X T ι_aut E_arch : Type*} [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [NormedAddCommGroup E_arch] [InnerProductSpace ℂ E_arch] [FiniteDimensional ℂ E_arch]
    (A_unscaled : MarkedPeterssonDatum G X T)
    (F : Finset ℕ) (hF : ∀ p ∈ F, 1 ≤ p)
    (g_p e_p : ℕ → ℝ)
    (b_p A_scale f a m R x99 : ℝ)
    (S_gen : Set X) (hS_sub : S_gen ⊆ (A_unscaled.ramifiedSource : Set X))
    (hS_span : Submodule.span ℂ S_gen = A_unscaled.ramifiedSource)
    (Θ_embed : ι_aut → A_unscaled.goodSpace →ₗ[ℂ] E_arch)
    (he : (∑ p ∈ F, e_p p * Real.log (p : ℝ)) ≤ f * a * (Real.log b_p) ^ 3)
    (hFlog : (∑ p ∈ F, Real.log (p : ℝ)) ≤ b_p)
    (hL : 4 * (f * a * (Real.log b_p) ^ 3) + 2 * b_p + x99 ≤ f * a * (Real.log b_p) ^ 4)
    (hunscaled_norm :
      ∀ σ : ι_aut, ∀ g : G, ∀ ϕ ∈ S_gen,
        ‖Θ_embed σ (A_unscaled.marked g ϕ)‖ ^ 2 ≤
          Real.exp (A_scale - m * R + 2 * (∑ p ∈ F, g_p p * Real.log (p : ℝ)) +
            2 * (f * a * (Real.log b_p) ^ 3) + x99))
    (indBound : Finset G → ℝ)
    (hind_le :
      ∀ t : Finset G,
        indBound t ≤ 2 * (t.card : ℝ) * (finrank ℂ A_unscaled.ramifiedSource : ℝ) *
          (f * a) * (Real.log b_p) ^ 3) :
    let hc : (cB F g_p e_p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (cB_pos F (fun p hp => lt_of_lt_of_le Nat.zero_lt_one (hF p hp)) g_p e_p).ne'
    Prop22_1MarkedInput (scaledMarkedDatum A_unscaled (cB F g_p e_p : ℂ) hc)
      ι_aut E_arch b_p A_scale f a m R :=
  { S_gen := S_gen
    hS_sub := hS_sub
    hS_span := hS_span
    Θ_embed := Θ_embed
    hnorm_sq := fun σ g ϕ hϕ => by
      change ‖Θ_embed σ ((cB F g_p e_p : ℂ) • A_unscaled.marked g ϕ)‖ ^ 2 ≤
        Real.exp (A_scale - m * R + f * a * (Real.log b_p) ^ 4)
      rw [map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (cB_pos F (fun p hp => lt_of_lt_of_le Nat.zero_lt_one (hF p hp)) g_p e_p).le,
        mul_pow]
      have h1 := mul_le_mul_of_nonneg_left (hunscaled_norm σ g ϕ hϕ)
        (sq_nonneg (cB F g_p e_p))
      exact h1.trans (prop7_10_archimedean_norm_sq F hF g_p e_p he hFlog hL)
    indBound := indBound
    hind_le := fun t => hind_le t }

end RHAssembly.Prop7_10
