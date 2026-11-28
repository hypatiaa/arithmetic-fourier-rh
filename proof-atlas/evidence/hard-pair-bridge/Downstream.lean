import PrimeOffsets

open RHConnections.ArithmeticFourierInversion RHConnections.MertensCriterion
open DivisorPair

namespace HardPair.Downstream

/-- The signed harmonic row is precisely the B=1 specialization of the arithmetic
Fourier sum used in the Mertens equivalence. -/
theorem signedRow_eq_S_one (t : ℕ) : (OuterMatching.signedRow t : ℝ) = S 1 t := by
  rw [row_eq]
  have hg : g 1 = recip := by ext k; simp [g_apply, recip]
  unfold S
  rw [hg, mul_comm]
  rfl

private theorem sqrt_le_power {t : ℕ} (ht : 1 ≤ t) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    (t.sqrt : ℝ) ≤ (t : ℝ)^θ := by
  have hs : (t.sqrt : ℝ)*(t.sqrt : ℝ) ≤ (t:ℝ) := by exact_mod_cast Nat.sqrt_le t
  have hr := Real.sqrt_le_sqrt hs
  rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_eq_rpow] at hr
  exact hr.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) hθ)

theorem scalar_remainder_shift : ∃ K : ℝ, 0 ≤ K ∧ ∀ {θ : ℝ}, 1/2 ≤ θ →
    ∀ t : ℕ, 1 ≤ t → |S 1 t - R t| ≤ K*(t:ℝ)^θ := by
  obtain ⟨a,ha,hA⟩ := A_sqrt
  refine ⟨2*a+9, by positivity, ?_⟩
  intro θ hθ t ht
  have eq := divisor_pair_identity t
  rw [signedRow_eq_S_one] at eq
  obtain ⟨loA,hiA⟩ := abs_le.mp (hA t)
  obtain ⟨loD,hiD⟩ := diagonal_sqrt t
  apply le_trans (b := (2*a+9)*(t.sqrt:ℝ))
  · apply abs_le.mpr
    constructor <;> linarith [show 0≤(t.sqrt:ℝ) by positivity]
  · exact mul_le_mul_of_nonneg_left (sqrt_le_power ht hθ) (by positivity)

theorem remainder_power_iff_S_one {θ : ℝ} (hθ : 1/2 ≤ θ) :
    NaturalPowerBound R θ ↔ NaturalPowerBound (S 1) θ := by
  obtain ⟨K,hK,h⟩ := scalar_remainder_shift
  have shift := h hθ
  constructor
  · rintro ⟨C,hC,bound⟩
    refine ⟨C+K,by positivity,fun t ht => ?_⟩
    have b := abs_le.mp (bound t ht)
    have d := abs_le.mp (shift t ht)
    apply abs_le.mpr
    constructor <;> linarith
  · rintro ⟨C,hC,bound⟩
    refine ⟨C+K,by positivity,fun t ht => ?_⟩
    have b := abs_le.mp (bound t ht)
    have d := abs_le.mp (shift t ht)
    apply abs_le.mpr
    constructor <;> linarith

/-- This is an equivalence with mathlib's RiemannHypothesis proposition.
The forward proof goes through the two-sided Mertens criterion. -/
theorem remainder_bounds_iff_riemannHypothesis :
    (∀ ε : ℝ, 0 < ε → NaturalPowerBound R (1/2+ε)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply riemannHypothesis_of_mertens
    apply mertensCancellation_of_natural_power_bounds
    intro ε hε
    exact (M_power_bound_iff_S 1 (by linarith : 0 < 1/2+ε)).mpr
      ((remainder_power_iff_S_one (by linarith : 1/2 ≤ 1/2+ε)).mp (h ε hε))
  · intro hRH ε hε
    apply (remainder_power_iff_S_one (by linarith : 1/2 ≤ 1/2+ε)).mpr
    exact (M_power_bound_iff_S 1 (by linarith : 0 < 1/2+ε)).mp
      (natural_mertens_bounds_of_RH hRH ε hε)


open Filter

/-- An eventual upper power bound, with no lower-bound or absolute-value hypothesis. -/
def UpperPower (F : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℕ in atTop, F t ≤ C*(t:ℝ)^a

theorem upper_remainder_iff_scalar {a : ℝ} (ha : 1/2 ≤ a) :
    UpperPower R a ↔ UpperPower (S 1) a := by
  obtain ⟨K,hK,h⟩ := scalar_remainder_shift
  constructor
  · rintro ⟨C,hC,hbound⟩
    refine ⟨C+K,by positivity,?_⟩
    filter_upwards [hbound,eventually_ge_atTop (1:ℕ)] with t ht hn
    have err := (abs_le.mp (h ha t hn)).2
    linarith
  · rintro ⟨C,hC,hbound⟩
    refine ⟨C+K,by positivity,?_⟩
    filter_upwards [hbound,eventually_ge_atTop (1:ℕ)] with t ht hn
    have err := (abs_le.mp (h ha t hn)).1
    linarith

theorem zero_free_of_upper_remainder {a : ℝ} (ha : 1/2 ≤ a) (ha1 : a < 1)
    (h : UpperPower R a) : ∀ s : ℂ, a < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨C,hC,hs⟩ := (upper_remainder_iff_scalar ha).mp h
  apply zero_free_of_one_sided_fourier_scalar 1 (σ := -1) (C := C) (by linarith) ha1
    (Or.inr rfl) hC
  simpa only [neg_one_mul,neg_le_neg_iff] using hs

theorem upper_remainder_iff_riemannHypothesis :
    (∀ ε : ℝ, 0 < ε → UpperPower R (1/2+ε)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (rh_iff_one_sided_fourier_scalar 1 (σ := -1) (Or.inr rfl)).mpr
    intro ε hε
    obtain ⟨C,hC,hs⟩ := (upper_remainder_iff_scalar (by linarith : 1/2 ≤ 1/2+ε)).mp (h ε hε)
    exact ⟨C,hC,by simpa only [neg_one_mul,neg_le_neg_iff] using hs⟩
  · intro hRH ε hε
    obtain ⟨C,hC,h⟩ := remainder_bounds_iff_riemannHypothesis.mpr hRH ε hε
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
    exact (le_abs_self _).trans (h t ht)

theorem riemannHypothesis_of_upper_sqrt (h : UpperPower R (1/2)) : RiemannHypothesis :=
  RHConnections.PoleCompensation.riemannHypothesis_of_right_zero_free
    (zero_free_of_upper_remainder le_rfl (by norm_num) h)

#print axioms scalar_remainder_shift
#print axioms upper_remainder_iff_scalar
#print axioms zero_free_of_upper_remainder
#print axioms upper_remainder_iff_riemannHypothesis
#print axioms riemannHypothesis_of_upper_sqrt

#print axioms signedRow_eq_S_one
#print axioms remainder_power_iff_S_one
#print axioms remainder_bounds_iff_riemannHypothesis
end HardPair.Downstream
