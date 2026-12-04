import LiuCompletionSupport
import Prop7_10Normalization
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The archimedean and coefficient-place interfaces use the same lifted tuple. -/

noncomputable section

namespace LiuTierA

open scoped BigOperators
open RHAssembly.Prop7_10

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The coefficient automorphism acts after applying the trivial lift. -/
def conjugatedLift {I : Type*} (theta : V →ₗ[ℂ] (I → ℂ))
    (σ : ℂ ≃+* ℂ) (v : V) : I → ℂ :=
  fun i => σ (theta v i)

theorem conjugatedLift_smul {I : Type*} (theta : V →ₗ[ℂ] (I → ℂ))
    (σ : ℂ ≃+* ℂ) (c : ℂ) (v : V) :
    conjugatedLift theta σ (c • v) = σ c • conjugatedLift theta σ v := by
  funext i
  simp [conjugatedLift, Pi.smul_apply, smul_eq_mul]

/-- The common rational scalar in Proposition 7.10, viewed in the real numbers. -/
abbrev clearingScalar (F : Finset ℕ) (g e : ℕ → ℝ) : ℝ :=
  cB F g e

theorem conjugatedLift_clearingScalar {I : Type*}
    (theta : V →ₗ[ℂ] (I → ℂ)) (σ : ℂ ≃+* ℂ) (v : V)
    (F : Finset ℕ) (g e : ℕ → ℝ) :
    conjugatedLift theta σ ((clearingScalar F g e : ℂ) • v) =
      (clearingScalar F g e : ℂ) • conjugatedLift theta σ v := by
  have hc : (clearingScalar F g e : ℂ) =
      ∏ p ∈ F, (p : ℂ) ^ (-(Int.floor (g p - e p))) := by
    simp only [clearingScalar, cB, Complex.ofReal_prod, Complex.ofReal_zpow, Complex.ofReal_natCast]
  exact (congrArg (fun c : ℂ => conjugatedLift theta σ (c • v)) hc).trans
    ((LiuCompletion.archimedean_clearing_scale theta σ F (fun p => -(Int.floor (g p - e p))) v).trans
      ((congrArg (fun c : ℂ => c • conjugatedLift theta σ v) hc).symm))

/-- The place norm of the normalization scalar follows from its values on
the rational primes, including the case of a place outside the support. -/
theorem localAbs_clearingScalar (localAbs : ℂ →*₀ ℝ) (p : ℕ)
    (F : Finset ℕ) (g e : ℕ → ℝ)
    (hPrimeAbs : ∀ q ∈ F, localAbs (q : ℂ) = if q = p then (p : ℝ)⁻¹ else 1)
    (hOutside : p ∉ F → g p = e p) :
    localAbs (clearingScalar F g e : ℂ) =
      (p : ℝ) ^ ((Int.floor (g p - e p) : ℤ) : ℝ) := by
  have hprod : localAbs (clearingScalar F g e : ℂ) =
      ∏ q ∈ F, localAbs (q : ℂ) ^ (-(Int.floor (g q - e q))) := by
    simp only [clearingScalar, cB, Complex.ofReal_prod, Complex.ofReal_zpow,
      Complex.ofReal_natCast, map_prod, map_zpow₀]
  rw [hprod]
  by_cases hp : p ∈ F
  · have hpAbs : localAbs (p : ℂ) = (p : ℝ)⁻¹ := by simpa using hPrimeAbs p hp
    rw [Finset.prod_eq_single_of_mem p hp (fun q hq hqp => by simp [hPrimeAbs q hq, hqp]),
      hpAbs, ← Real.rpow_intCast, Int.cast_neg, Real.rpow_neg_eq_inv_rpow]
    simp
  · rw [Finset.prod_eq_one (fun q hq => by
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      simp [hPrimeAbs q hq, hqp])]
    simp [hOutside hp]

/-- The floor shift cancels the unscaled bound at a coefficient prime. -/
theorem normalized_gauge_bound {p : ℕ} (hp : 1 ≤ p) (g e q q' : ℝ)
    (hq : q ≤ (p : ℝ) ^ (e - g))
    (hq' : q' ≤ (p : ℝ) ^ ((Int.floor (g - e) : ℤ) : ℝ) * q) : q' ≤ 1 := by
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp'
  have hfloor : ((Int.floor (g - e) : ℤ) : ℝ) + (e - g) ≤ 0 := by
    linarith [Int.floor_le (g - e)]
  calc
    q' ≤ (p : ℝ) ^ ((Int.floor (g - e) : ℤ) : ℝ) * q := hq'
    _ ≤ (p : ℝ) ^ ((Int.floor (g - e) : ℤ) : ℝ) * (p : ℝ) ^ (e - g) :=
      mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hp0.le _)
    _ = (p : ℝ) ^ (((Int.floor (g - e) : ℤ) : ℝ) + (e - g)) :=
      (Real.rpow_add hp0 _ _).symm
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp' hfloor

/-- Proposition 7.10's norm transfer for the coordinatewise conjugated lift. -/
theorem conjugatedLift_norm_sq_of_prop7_10 {I H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (theta : V →ₗ[ℂ] (I → ℂ)) (metric : (I → ℂ) →ₗ[ℂ] H)
    (σ : ℂ ≃+* ℂ) (v : V) (F : Finset ℕ) (g e : ℕ → ℝ)
    (hF : ∀ p ∈ F, 1 ≤ p) {A m R E₀ b x L : ℝ}
    (he : (∑ p ∈ F, e p * Real.log (p : ℝ)) ≤ E₀)
    (hFlog : (∑ p ∈ F, Real.log (p : ℝ)) ≤ b)
    (hL : 4 * E₀ + 2 * b + x ≤ L)
    (hunscaled :
      ‖metric (conjugatedLift theta σ v)‖ ^ 2 ≤
        Real.exp (A - m * R + 2 * (∑ p ∈ F, g p * Real.log (p : ℝ)) + 2 * E₀ + x)) :
    ‖metric (conjugatedLift theta σ ((clearingScalar F g e : ℂ) • v))‖ ^ 2 ≤
      Real.exp (A - m * R + L) := by
  have hc := cB_pos F (fun p hp => lt_of_lt_of_le Nat.zero_lt_one (hF p hp)) g e
  rw [conjugatedLift_clearingScalar, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hc.le, mul_pow]
  exact (mul_le_mul_of_nonneg_left hunscaled (sq_nonneg (clearingScalar F g e))).trans
    (prop7_10_archimedean_norm_sq F hF g e he hFlog hL)

variable {J Place Twist : Type*} [Fintype J] [DecidableEq J]
variable {Coord : Twist → Type*}

/-- Column `j` of the lifted tuple after applying a coefficient matrix. -/
def clearedColumn {I : Type*} (theta : V →ₗ[ℂ] (I → ℂ)) (y : J → V)
    (C : Matrix J J ℂ) (j : J) : I → ℂ :=
  ∑ i, C i j • theta (y i)

/-- Liu's `Ind(y) ≤ δ`. The matrix at a place is picked before the twist. -/
def TupleClearing (prime : Place → ℕ) (allowed : ℕ → Twist → Prop)
    (integralCoeff : Place → Subring ℂ) (valuation : Place → ℂ → ℝ)
    (theta : (ξ : Twist) → V →ₗ[ℂ] (Coord ξ → ℂ))
    (unitGauge : (κ : Place) → (ξ : Twist) → (Coord ξ → ℂ) → Prop)
    (y : J → V) (δ : ℝ) : Prop :=
  ∃ charge : ℕ → ℝ, (∀ p, 0 ≤ charge p) ∧
    (∀ U : Finset ℕ, (∑ p ∈ U, charge p * Real.log (p : ℝ)) ≤ δ) ∧
    ∀ κ, ∃ C : Matrix J J ℂ, (∀ i j, C i j ∈ integralCoeff κ) ∧
      C.det ≠ 0 ∧ valuation κ C.det ≤ charge (prime κ) ∧
      ∀ ξ, allowed (prime κ) ξ → ∀ j, unitGauge κ ξ (clearedColumn (theta ξ) y C j)

/-- Transfer an unscaled local matrix and its gauge estimate to the same tuple
after common normalization. The scaling law is the local norm of the rational
scalar, and the unscaled gauge estimate must hold for every allowed twist. -/
theorem tupleClearing_of_prop7_10
    (prime : Place → ℕ) (hprime : ∀ κ, 1 ≤ prime κ) (allowed : ℕ → Twist → Prop)
    (integralCoeff : Place → Subring ℂ) (valuation : Place → ℂ → ℝ)
    (theta : (ξ : Twist) → V →ₗ[ℂ] (Coord ξ → ℂ))
    (gauge : (κ : Place) → (ξ : Twist) → (Coord ξ → ℂ) → ℝ)
    (y : J → V) (F : Finset ℕ) (g e : ℕ → ℝ) {dim limit E₀ : ℝ}
    (hdim : 0 ≤ dim) (hlim : dim ≤ limit) (he : ∀ p, 0 ≤ e p)
    (hOutside : ∀ p ∉ F, e p = 0) (hgOutside : ∀ p ∉ F, g p = e p)
    (hBudget : (∑ p ∈ F, e p * Real.log (p : ℝ)) ≤ E₀) (hE₀ : 0 ≤ E₀)
    (localAbs : Place → ℂ →*₀ ℝ)
    (hPrimeAbs : ∀ κ q, q ∈ F →
      localAbs κ (q : ℂ) = if q = prime κ then (prime κ : ℝ)⁻¹ else 1)
    (hGaugeSmul : ∀ κ ξ (c : ℂ) (x : Coord ξ → ℂ),
      gauge κ ξ (c • x) = localAbs κ c * gauge κ ξ x)
    (hLocal : ∀ κ, ∃ C : Matrix J J ℂ, (∀ i j, C i j ∈ integralCoeff κ) ∧
      C.det ≠ 0 ∧ valuation κ C.det ≤ dim * e (prime κ) ∧
      ∀ ξ, allowed (prime κ) ξ → ∀ j,
        gauge κ ξ (clearedColumn (theta ξ) y C j) ≤
          (prime κ : ℝ) ^ (e (prime κ) - g (prime κ))) :
    TupleClearing prime allowed integralCoeff valuation theta (fun κ ξ x => gauge κ ξ x ≤ 1)
      (fun i => (clearingScalar F g e : ℂ) • y i) (limit * E₀) := by
  classical
  choose C hEntries hDet hCost hGauge using hLocal
  obtain ⟨charge, hcharge, hcost, hsum⟩ :=
    LiuCompletion.prime_independent_charge prime (fun κ => valuation κ (C κ).det)
      F e hdim hlim he hOutside hCost hBudget hE₀
  refine ⟨charge, hcharge, hsum, fun κ => ⟨C κ, hEntries κ, hDet κ, hcost κ, ?_⟩⟩
  intro ξ hξ j
  have hcolumns : clearedColumn (theta ξ) (fun i => (clearingScalar F g e : ℂ) • y i) (C κ) j =
      (clearingScalar F g e : ℂ) • clearedColumn (theta ξ) y (C κ) j := by
    dsimp only [clearedColumn]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = C κ i j • ((clearingScalar F g e : ℂ) • theta ξ (y i)) :=
        congrArg (fun z : Coord ξ → ℂ => C κ i j • z)
          (map_smul (theta ξ) (clearingScalar F g e : ℂ) (y i))
      _ = _ := smul_comm (C κ i j) (clearingScalar F g e : ℂ) (theta ξ (y i))
  rw [hcolumns]
  have hscale := hGaugeSmul κ ξ (clearingScalar F g e : ℂ) (clearedColumn (theta ξ) y (C κ) j)
  rw [localAbs_clearingScalar (localAbs κ) (prime κ) F g e (hPrimeAbs κ) (hgOutside (prime κ))]
    at hscale
  exact normalized_gauge_bound (hprime κ) _ _ _ _ (hGauge κ ξ hξ j) hscale.le

end LiuTierA

#print axioms LiuTierA.conjugatedLift_smul
#print axioms LiuTierA.conjugatedLift_clearingScalar
#print axioms LiuTierA.localAbs_clearingScalar
#print axioms LiuTierA.conjugatedLift_norm_sq_of_prop7_10
#print axioms LiuTierA.tupleClearing_of_prop7_10
