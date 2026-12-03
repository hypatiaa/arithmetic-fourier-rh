import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic
import Prop7_10Normalization
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

-- Source section: LiuCompletionSupport.lean
/-!
# Uniform local certificates and a shared lattice completion

These lemmas isolate the finite arguments of Liu §§22.3, 23, and 44.3.
The period, valuation, and integral gauge inputs are explicit hypotheses.
-/

open scoped BigOperators
open Filter Set

namespace LiuCompletion

/-- Liu's lower scale bound dominates the polynomial archimedean loss
for each fixed positive exponent. It also gives the log floor used by
the previously replayed Proposition 7.10 margin lemma. -/
theorem eventually_liu_scale {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ b : ℝ, Real.exp (x ^ ε) ≤ b →
      x ^ n ≤ b ∧ 128 ≤ Real.log b := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hnInv : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hSmallEventually : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x‖ ≤ (1 / ((n : ℝ) + 1)) * ‖x ^ ε‖ :=
    (isLittleO_log_rpow_atTop hε).bound hnInv
  have hLargeEventually : ∀ᶠ x : ℝ in atTop, 128 ≤ x ^ ε :=
    (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop (128 : ℝ))
  filter_upwards [hSmallEventually, eventually_ge_atTop (1 : ℝ), hLargeEventually]
    with x hSmall hx hLarge b hb
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog₀ : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxpow₀ : 0 ≤ x ^ ε := Real.rpow_nonneg hx₀.le _
  have hRatio : Real.log x ≤ x ^ ε / ((n : ℝ) + 1) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog₀, abs_of_nonneg hxpow₀,
      one_div, div_eq_mul_inv, one_mul, mul_comm] using hSmall
  have hMul : Real.log x * ((n : ℝ) + 1) ≤ x ^ ε := (le_div_iff₀ hn).mp hRatio
  have hLog : (n : ℝ) * Real.log x ≤ x ^ ε := by
    nlinarith only [hMul, hlog₀]
  refine ⟨?_, hLarge.trans ?_⟩
  · calc
      x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
        rw [Real.exp_nat_mul, Real.exp_log hx₀]
      _ ≤ Real.exp (x ^ ε) := Real.exp_le_exp.mpr hLog
      _ ≤ b := hb
  · simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos _) hb)

/-- The finite factorization part of RT3, with one allowance for each
rational prime and no dependence on a coefficient embedding. -/
theorem factorization_log_budget (A : ℕ) (hA : A ≠ 0) (U : Finset ℕ) :
    ∑ p ∈ U, (A.factorization p : ℝ) * Real.log p ≤ Real.log A := by
  classical
  have hprod : (∏ p ∈ A.primeFactors, (p : ℝ) ^ A.factorization p) = (A : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hA).symm
  have hsum : ∑ p ∈ A.primeFactors, (A.factorization p : ℝ) * Real.log p = Real.log A := by
    calc
      _ = ∑ p ∈ A.primeFactors, Real.log ((p : ℝ) ^ A.factorization p) := by
        simp only [Real.log_pow]
      _ = Real.log (∏ p ∈ A.primeFactors, (p : ℝ) ^ A.factorization p) := by
        symm
        apply Real.log_prod
        intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
      _ = Real.log A := congrArg Real.log hprod
  have hcut : (∑ p ∈ U, (A.factorization p : ℝ) * Real.log p) =
      ∑ p ∈ U ∩ A.primeFactors, (A.factorization p : ℝ) * Real.log p := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro p hp hp'
    have hout : p ∉ A.primeFactors := fun h => hp' (Finset.mem_inter.mpr ⟨hp, h⟩)
    have hzero : A.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hout)
    simp [hzero]
  rw [hcut, ← hsum]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
  exact fun p _ _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg p)

/-- The additional dyadic term in RT3 costs at most two for every finite
set of rational primes. A finite geometric identity suffices. -/
theorem dyadic_log_budget (U : Finset ℕ) :
    ∑ p ∈ U, (1 / 2 : ℝ) ^ p * Real.log p ≤ 2 := by
  have hgeom (N : ℕ) :
      (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * n) =
        2 - (2 * (N : ℝ) + 2) * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, Nat.cast_succ]
      ring
  have hsubset : U ⊆ Finset.range (U.sup id + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hp))
  calc
    (∑ p ∈ U, (1 / 2 : ℝ) ^ p * Real.log p) ≤ ∑ p ∈ U, (1 / 2 : ℝ) ^ p * p := by
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hp : p = 0
      · simp [hp]
      · have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
        linarith [Real.log_le_sub_one_of_pos hp']
    _ ≤ ∑ p ∈ Finset.range (U.sup id + 1), (1 / 2 : ℝ) ^ p * p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    _ ≤ 2 := by
      rw [hgeom]
      exact sub_le_self _ (by positivity)

/-- Derive the RT3 budget for the actual allowance formula
`C v_p(A_aut) + 2^(-p)`, with `C = (4f + 3)r` in Liu's application. -/
theorem rt3_prime_budget (A : ℕ) (hA : A ≠ 0) {C x₁ : ℝ}
    (hC : 0 ≤ C) (hScale : C * Real.log A + 2 ≤ x₁) (U : Finset ℕ) :
    ∑ p ∈ U, (C * (A.factorization p : ℝ) + (1 / 2 : ℝ) ^ p) * Real.log p ≤ x₁ := by
  calc
    _ = C * (∑ p ∈ U, (A.factorization p : ℝ) * Real.log p) +
        ∑ p ∈ U, (1 / 2 : ℝ) ^ p * Real.log p := by
          simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ C * Real.log A + 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (factorization_log_budget A hA U) hC)
        (dyadic_log_budget U)
    _ ≤ x₁ := hScale

/-- In Proposition 44.3 the twist is indexed by the first place. At its
conjugate one evaluates the same product, with the same prime allowance.
The RT1 per-cell valuation bounds and RT3 prime budget give a single
height allowance for the entire family. -/
theorem conjugate_pair_height
    {Place : Type*} (conjugate : Place → Place) (prime : Place → ℕ)
    (hprime : ∀ k, prime (conjugate k) = prime k)
    (m : ℕ) {t x₁ b : ℝ} (ht : 0 ≤ t)
    (allowance : ℕ → ℝ)
    (ratioVal : Place → Place → Fin m × Fin m → ℝ)
    (invPairVal : Place → Place → ℝ)
    (hFactor : ∀ k l, l = k ∨ l = conjugate k →
      invPairVal k l = -2 * ∑ ij, ratioVal k l ij)
    (hRT1 : ∀ k l, l = k ∨ l = conjugate k →
      ∀ ij, ratioVal k l ij ≤ t * allowance (prime l))
    (hRT3 : ∀ U : Finset ℕ, ∑ p ∈ U, allowance p * Real.log p ≤ x₁)
    (hSize : 2 * (m : ℝ)^2 * t * x₁ ≤ b) :
    ∃ j : ℝ, j ≤ b ∧
      (∀ k l, l = k ∨ l = conjugate k →
        -(2 * (m : ℝ)^2 * t * allowance (prime k)) ≤ invPairVal k l) ∧
      ∀ U : Finset ℕ, ∑ p ∈ U, (2 * (m : ℝ)^2 * t * allowance p) * Real.log p ≤ j := by
  refine ⟨2 * (m : ℝ)^2 * t * x₁, hSize, ?_, ?_⟩
  · intro k l hl
    have hp : prime l = prime k := by
      rcases hl with rfl | rfl
      · rfl
      · exact hprime k
    have hs : (∑ ij, ratioVal k l ij) ≤ (m : ℝ)^2 * (t * allowance (prime k)) := by
      calc
        (∑ ij, ratioVal k l ij) ≤ ∑ _ij : Fin m × Fin m, t * allowance (prime k) :=
          Finset.sum_le_sum fun ij _ => by simpa only [hp] using hRT1 k l hl ij
        _ = _ := by simp [Fintype.card_prod, pow_two, mul_assoc]
    rw [hFactor k l hl]
    linarith only [hs]
  · intro U
    have hc : 0 ≤ 2 * (m : ℝ)^2 * t := by positivity
    simpa only [mul_assoc, ← Finset.mul_sum] using
      (mul_le_mul_of_nonneg_left (hRT3 U) hc)

/-- The same scalar and twist for a selected place clear every projected
generator at both places, provided each translated term lies in the
corresponding integral gauge. The generator set and character coefficients
are fixed outside the quantifiers over coefficient places. -/
theorem common_clearing_of_projected_generators
    {R V W Place Twist G I : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (conjugate : Place → Place) (chooseTwist : Place → Twist) (gamma : Place → R)
    (gauge : Place → Submodule R W) (theta : Place → Twist → V →ₗ[R] W)
    (translate : G → V →ₗ[R] V) (coeff : G → R) (support : Finset G)
    (generator : I → V)
    (hIntegral : ∀ k l, l = k ∨ l = conjugate k →
      ∀ g ∈ support, ∀ i,
        gamma k • theta l (chooseTwist k) (translate g (generator i)) ∈ gauge l) :
    ∀ k l, l = k ∨ l = conjugate k → ∀ i,
      gamma k • theta l (chooseTwist k)
        (∑ g ∈ support, coeff g • translate g (generator i)) ∈ gauge l := by
  intro k l hl i
  rw [map_sum, Finset.smul_sum]
  refine (gauge l).sum_mem ?_
  intro g hg
  rw [map_smul, smul_comm (gamma k) (coeff g)]
  exact (gauge l).smul_mem _ (hIntegral k l hl g hg i)

/-- Proposition 22.1's signed-place determinant allowances are bounded by
one nonnegative charge per rational prime. This lemma carries the global
prime budget from a fixed finite exceptional set to every finite set of
primes, including sets containing uncharged primes. -/
theorem prime_independent_charge
    {Place : Type*} (prime : Place → ℕ) (vdet : Place → ℝ)
    (exceptional : Finset ℕ) (allowance : ℕ → ℝ) {dim limit index : ℝ}
    (hdim : 0 ≤ dim) (hle : dim ≤ limit) (hAllow : ∀ p, 0 ≤ allowance p)
    (hOutside : ∀ p ∉ exceptional, allowance p = 0)
    (hLocal : ∀ k, vdet k ≤ dim * allowance (prime k))
    (hBudget : ∑ p ∈ exceptional, allowance p * Real.log p ≤ index)
    (hIndex : 0 ≤ index) :
    ∃ charge : ℕ → ℝ, (∀ p, 0 ≤ charge p) ∧
      (∀ k, vdet k ≤ charge (prime k)) ∧
      ∀ U : Finset ℕ, ∑ p ∈ U, charge p * Real.log p ≤ limit * index := by
  classical
  refine ⟨fun p => dim * allowance p, fun p => mul_nonneg hdim (hAllow p), hLocal, ?_⟩
  intro U
  have hcut : (∑ p ∈ U, allowance p * Real.log p) =
      ∑ p ∈ U ∩ exceptional, allowance p * Real.log p := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro p hp hp'
    have hNot : p ∉ exceptional := fun h => hp' (Finset.mem_inter.mpr ⟨hp, h⟩)
    simp [hOutside p hNot]
  have hsum : (∑ p ∈ U, allowance p * Real.log p) ≤ index := by
    rw [hcut]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_).trans hBudget
    intro p _ _
    exact mul_nonneg (hAllow p) (Real.log_natCast_nonneg p)
  calc
    (∑ p ∈ U, (dim * allowance p) * Real.log p) =
        dim * ∑ p ∈ U, allowance p * Real.log p := by
          simp only [mul_assoc, Finset.mul_sum]
    _ ≤ dim * index := mul_le_mul_of_nonneg_left hsum hdim
    _ ≤ limit * index := mul_le_mul_of_nonneg_right hle hIndex

/-- The rational clearing scalar commutes with the actual coordinatewise
action of a complex field automorphism. The embedding action itself can
therefore remain semilinear when applying the norm estimate. -/
theorem archimedean_clearing_scale
    {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (theta : V →ₗ[ℂ] (I → ℂ)) (sigma : ℂ ≃+* ℂ)
    (primes : Finset ℕ) (shift : ℕ → ℤ) (v : V) :
    let c : ℂ := ∏ p ∈ primes, (p : ℂ) ^ shift p
    (fun i => sigma (theta (c • v) i)) = c • (fun i => sigma (theta v i)) := by
  dsimp only
  funext i
  simp [Pi.smul_apply, smul_eq_mul, map_prod]

/-- The kernel propagation in Liu §44.1 proves a zero kernel for the
whole chain before any division by the comparison scalar. This is
the induction from the first-arrow return and (GC2). -/
theorem chain_zero_kernel_of_return
    {I : Type*} (next : I → I) (V : I → Type*) (W : ℕ → I → Type*)
    [∀ i, Zero (V i)] [∀ n i, Zero (W n i)]
    (returnMap : ∀ i, V i → V (next i))
    (chain : ∀ n i, V i → W n i)
    (hReturn : ∀ i v, returnMap i v = 0 → v = 0)
    (hBase : ∀ i v, chain 0 i v = 0 → v = 0)
    (hStep : ∀ n i v, chain (n + 1) i v = 0 → chain n (next i) (returnMap i v) = 0) :
    ∀ n i v, chain n i v = 0 → v = 0 := by
  intro n
  induction n with
  | zero => exact hBase
  | succ n ih =>
    intro i v hz
    exact hReturn i v (ih (next i) (returnMap i v) (hStep n i v hz))

/-- A single completion drawn from the prescribed spanning set works for
every injective comparison lift, with the prescribed independent vectors
included. Neither the completed index set nor the basis depends on the
choice of comparison lift. -/
theorem shared_completion
    {K V W I Twist : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (y : I → V) (hy : LinearIndependent K y) (Z : Set V)
    (hZ : ⊤ ≤ Submodule.span K Z)
    (lift : Twist → V →ₗ[K] W) (hInjective : ∀ ξ, Function.Injective (lift ξ)) :
    ∃ S : Set V, range y ⊆ S ∧ S \ range y ⊆ Z ∧
      ∃ B : Module.Basis S K V, (∀ x, B x = (x : V)) ∧
        ∀ ξ, LinearIndependent K (fun x => lift ξ (B x)) := by
  let indep := hy.linearIndepOn_id
  have hinc : range y ⊆ range y ∪ Z := subset_union_left
  have hspan : ⊤ ≤ Submodule.span K (range y ∪ Z) :=
    hZ.trans (Submodule.span_mono subset_union_right)
  refine ⟨indep.extend hinc, indep.subset_extend hinc, ?_,
    Module.Basis.extendLe indep hinc hspan,
    Module.Basis.extendLe_apply_self indep hinc hspan, ?_⟩
  · intro z hz
    exact (indep.extend_subset hinc hz.1).resolve_left hz.2
  · intro ξ
    exact (Module.Basis.extendLe indep hinc hspan).linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (hInjective ξ))

end LiuCompletion

#print axioms LiuCompletion.conjugate_pair_height
#print axioms LiuCompletion.eventually_liu_scale
#print axioms LiuCompletion.factorization_log_budget
#print axioms LiuCompletion.dyadic_log_budget
#print axioms LiuCompletion.rt3_prime_budget
#print axioms LiuCompletion.common_clearing_of_projected_generators
#print axioms LiuCompletion.prime_independent_charge
#print axioms LiuCompletion.archimedean_clearing_scale
#print axioms LiuCompletion.chain_zero_kernel_of_return
#print axioms LiuCompletion.shared_completion

-- Source section: LiuPrimeWeights.lean
open scoped BigOperators

namespace LiuTierA

/-- Local degrees are distributed over the embeddings of a rational prime.
The total finite-place cost of a prime-indexed charge is at most its
original prime budget when each fiber has weight at most one. -/
theorem weighted_prime_charge_le
    {Place : Type*} [Fintype Place] (prime : Place → ℕ) (weight : Place → ℝ)
    (charge : ℕ → ℝ) (hCharge : ∀ p, 0 ≤ charge p)
    (hFiber : ∀ p, (∑ κ ∈ Finset.univ.filter (fun κ => prime κ = p), weight κ) ≤ 1)
    {δ : ℝ} (hBudget : ∀ U : Finset ℕ, (∑ p ∈ U, charge p * Real.log p) ≤ δ) :
    (∑ κ, weight κ * (charge (prime κ) * Real.log (prime κ))) ≤ δ := by
  classical
  let U := Finset.univ.image prime
  have hMap : ∀ κ ∈ (Finset.univ : Finset Place), prime κ ∈ U :=
    fun κ hκ => Finset.mem_image_of_mem prime hκ
  calc
    _ = ∑ p ∈ U, ∑ κ ∈ Finset.univ.filter (fun κ => prime κ = p),
        weight κ * (charge (prime κ) * Real.log (prime κ)) :=
      (Finset.sum_fiberwise_of_maps_to hMap _).symm
    _ = ∑ p ∈ U, (∑ κ ∈ Finset.univ.filter (fun κ => prime κ = p), weight κ) *
        (charge p * Real.log p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun κ hκ => ?_
      rw [(Finset.mem_filter.mp hκ).2]
    _ ≤ ∑ p ∈ U, charge p * Real.log p :=
      Finset.sum_le_sum fun p _ => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hFiber p)
          (mul_nonneg (hCharge p) (Real.log_natCast_nonneg p))
    _ ≤ δ := hBudget U

/-- Convert the normalized valuation bound in the tuple certificate to a
lower bound for the logarithmic absolute value at a coefficient place. -/
theorem log_det_charge {p : ℕ} {valuation charge value : ℝ}
    (hc : valuation ≤ charge) (hvalue : value = -valuation * Real.log p) :
    -(charge * Real.log p) ≤ value := by
  rw [hvalue, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg p))

end LiuTierA

#print axioms LiuTierA.weighted_prime_charge_le
#print axioms LiuTierA.log_det_charge

-- Source section: LiuSemilinearAdapter.lean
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
