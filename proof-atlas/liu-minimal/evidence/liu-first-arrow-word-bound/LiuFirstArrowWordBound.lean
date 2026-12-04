import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Banach

/-! The weighted-word majorant in Liu §34.2.2. The letters can be indexed by all
places and local moves, and the operators by the nonidentity lattice cosets.
The arithmetic construction of a chosen word for each coset is an input. -/

open scoped ENNReal

namespace LiuFirstArrow

/-- Words of length `n` over the alphabet of local moves. -/
def MoveWord (A : Type*) (n : ℕ) : Type _ :=
  Nat.rec PUnit (fun _ tail => A × tail) n

/-- Multiply the step weights along a word. -/
noncomputable def wordWeight {A : Type*} (w : A → ℝ≥0∞) (n : ℕ) :
    MoveWord A n → ℝ≥0∞ :=
  Nat.rec (motive := fun k => MoveWord A k → ℝ≥0∞)
    (fun _ => 1) (fun _ tail p => w p.1 * tail p.2) n

theorem tsum_wordWeight {A : Type*} (w : A → ℝ≥0∞) (n : ℕ) :
    (∑' p : MoveWord A n, wordWeight w n p) = (∑' a, w a) ^ n := by
  induction n with
  | zero => simp [MoveWord, wordWeight]
  | succ n ih =>
      change (∑' p : A × MoveWord A n, w p.1 * wordWeight w n p.2) = _
      rw [ENNReal.tsum_prod (f := fun a p => w a * wordWeight w n p)]
      simp_rw [ENNReal.tsum_mul_left, ih]
      rw [ENNReal.tsum_mul_right, pow_succ']

/-- Selecting at most one coset per word gives the same geometric majorant,
even with infinitely many possible moves at each word length. -/
theorem chosenWord_mass {A I : Type*} (w : A → ℝ≥0∞)
    (word : I ↪ (Σ n : ℕ, MoveWord A (n + 1)))
    (mass : I → ℝ≥0∞) (hMass : ∀ i, mass i ≤ wordWeight w _ (word i).2)
    (η : ℝ) (hη : 0 ≤ η) (hlt : η < 1) (hStep : (∑' a, w a) ≤ ENNReal.ofReal η) :
    (∑' i, mass i) ≤ ENNReal.ofReal (η / (1 - η)) := by
  let weight : (Σ n : ℕ, MoveWord A (n + 1)) → ℝ≥0∞ :=
    fun p => wordWeight w (p.1 + 1) p.2
  calc
    (∑' i, mass i) ≤ ∑' i, weight (word i) := ENNReal.tsum_le_tsum hMass
    _ ≤ ∑' p, weight p := ENNReal.tsum_comp_le_tsum_of_injective word.injective _
    _ = ∑' n : ℕ, (∑' a, w a) ^ (n + 1) := by
      rw [ENNReal.tsum_sigma']
      simp_rw [weight, tsum_wordWeight]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (η ^ (n + 1)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [ENNReal.ofReal_pow hη]
      exact pow_le_pow_left' hStep _
    _ = ENNReal.ofReal (η / (1 - η)) := by
      have hs := summable_geometric_of_lt_one hη hlt
      have hs' : Summable (fun n : ℕ => η ^ (n + 1)) := by
        simpa only [pow_succ'] using hs.mul_left η
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hη (n + 1)) hs']
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one hη hlt, div_eq_mul_inv]

/-- Absolute operator-norm convergence and the perturbation estimate for the
nonidentity terms of the spherical series. -/
theorem chosenWord_operator_bound {A I E 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (w : A → ℝ≥0∞)
    (word : I ↪ (Σ n : ℕ, MoveWord A (n + 1)))
    (T : I → E →L[𝕜] E)
    (hTerm : ∀ i, (‖T i‖₊ : ℝ≥0∞) ≤ wordWeight w _ (word i).2)
    (η : ℝ) (hη : 0 ≤ η) (hlt : η < 1) (hStep : (∑' a, w a) ≤ ENNReal.ofReal η) :
    Summable T ∧ ‖(∑' i, T i)‖ ≤ η / (1 - η) := by
  have hmass := chosenWord_mass w word (fun i => (‖T i‖₊ : ℝ≥0∞)) hTerm η hη hlt hStep
  have hs : Summable (fun i => ‖T i‖₊) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass)
  have hsReal : Summable (fun i => ‖T i‖) := NNReal.summable_coe.mpr hs
  refine ⟨hsReal.of_norm, (norm_tsum_le_tsum_norm hsReal).trans ?_⟩
  have hnorm (i : I) : ENNReal.ofReal ‖T i‖ = (‖T i‖₊ : ℝ≥0∞) := by
    rw [ofReal_norm, enorm_eq_nnnorm]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  calc
    ENNReal.ofReal (∑' i, ‖T i‖) = ∑' i, ENNReal.ofReal ‖T i‖ :=
      ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (T i)) hsReal
    _ = ∑' i, (‖T i‖₊ : ℝ≥0∞) := tsum_congr hnorm
    _ ≤ ENNReal.ofReal (η / (1 - η)) := hmass

end LiuFirstArrow

#print axioms LiuFirstArrow.tsum_wordWeight
#print axioms LiuFirstArrow.chosenWord_mass
#print axioms LiuFirstArrow.chosenWord_operator_bound
