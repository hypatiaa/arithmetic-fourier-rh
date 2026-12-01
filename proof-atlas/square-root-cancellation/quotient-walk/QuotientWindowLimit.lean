import QuotientPrimeSupply
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter Finset MeasureTheory

namespace QuotientWindowLimit

/-- The logarithmically weighted reciprocal sum in the quotient prime window. -/
noncomputable def weighted (B d : ℕ) : ℝ :=
  ∑ p ∈ QuotientPrimeSupply.familyPrimes B d, Real.log (p : ℝ) / (p : ℝ)

private noncomputable def primeLog (p : ℕ) : ℝ := if p.Prime then Real.log (p : ℝ) else 0

private theorem sum_primeLog (x : ℝ) :
    ∑ p ∈ Icc 0 ⌊x⌋₊, primeLog p = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  rfl

private theorem invSq_integrable {x y : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc x y) := by
  refine ContinuousOn.integrableOn_Icc fun t ht => ?_
  have h : (t^2 : ℝ) ≠ 0 := pow_ne_zero _ (hx.trans_le ht.1).ne'
  exact ContinuousAt.continuousWithinAt (by fun_prop)

private theorem theta_div_sq_integrable {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => Chebyshev.theta t / t^2) volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy]
  simpa only [sum_primeLog, div_eq_mul_inv, mul_comm] using
    integrableOn_mul_sum_Icc primeLog (m := 0) hx.le (invSq_integrable (y := y) hx)

private theorem family_eq_filter {B d : ℕ} (h : 7 ≤ (B : ℝ)/d) :
    QuotientPrimeSupply.familyPrimes B d =
      (Ioc ⌊(B : ℝ)/d⌋₊ ⌊(6/5 : ℝ)*((B : ℝ)/d)⌋₊).filter Nat.Prime := by
  have h0 : (0 : ℝ) ≤ (B : ℝ)/d := by linarith
  have h7 : 7 ≤ ⌊(B : ℝ)/d⌋₊ := (Nat.le_floor_iff h0).2 (by exact h)
  have hlo : ⌊(B : ℝ)/d⌋₊ = B/d := Nat.floor_div_eq_div B d
  have hhi : ⌊(6/5 : ℝ)*((B : ℝ)/d)⌋₊ = 6*B/(5*d) := by
    rw [show (6/5 : ℝ)*((B : ℝ)/d) = (((6*B : ℕ) : ℝ) / ((5*d : ℕ) : ℝ)) by
      push_cast; rw [div_mul_div_comm]]
    exact Nat.floor_div_eq_div (6*B) (5*d)
  unfold QuotientPrimeSupply.familyPrimes
  rw [← hlo, ← hhi]
  ext p
  simp only [mem_filter, mem_Ioc]
  exact ⟨fun ⟨hb, hp, _⟩ => ⟨hb, hp⟩,
    fun ⟨hb, hp⟩ => ⟨hb, hp, h7.trans_lt hb.1⟩⟩

/-- Abel summation on the exact half-open family window. -/
theorem weighted_eq_abel {B d : ℕ} (h : 7 ≤ (B : ℝ)/d) :
    let x : ℝ := (B : ℝ)/d
    let y : ℝ := (6/5)*x
    weighted B d = Chebyshev.theta y / y - Chebyshev.theta x / x +
      ∫ t in x..y, Chebyshev.theta t / t^2 := by
  dsimp only
  let x : ℝ := (B : ℝ)/d
  let y : ℝ := (6/5)*x
  change weighted B d = Chebyshev.theta y / y - Chebyshev.theta x / x +
    ∫ t in x..y, Chebyshev.theta t / t^2
  have hx : 0 < x := by dsimp [x]; linarith
  have hxy : x ≤ y := by dsimp [y]; linarith
  have hdiff : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hx.trans_le ht.1).ne'
    fun_prop
  have hint : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc x y) := by
    rw [deriv_inv']
    change IntegrableOn (-(fun t : ℝ => (t^2)⁻¹)) (Set.Icc x y)
    exact (invSq_integrable (y := y) hx).neg
  have hab := sum_mul_eq_sub_sub_integral_mul primeLog hx.le hxy hdiff hint
  rw [← intervalIntegral.integral_of_le hxy] at hab
  simp_rw [sum_primeLog, deriv_inv', neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at hab
  have hs : weighted B d = ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (p : ℝ)⁻¹ * primeLog p := by
    rw [weighted, family_eq_filter h, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> simp [primeLog, hp, div_eq_mul_inv, mul_comm]
  rw [hs, hab]
  simp only [div_eq_mul_inv, mul_comm]

private theorem theta_ratio_tendsto
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1)) :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (nhds 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro v hv
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact hv.trans_le (div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le)
    · intro e he
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (((C+1)/e)^2)] with x hx hLarge
      have hs : (C+1)/e ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hLarge
      have hCE : C < Real.sqrt x * e := by linarith [(div_le_iff₀ he).1 hs]
      have hbound := mul_lt_mul_of_pos_right hCE (Real.sqrt_pos.2 hx)
      apply (div_lt_iff₀ hx).2
      refine (hC x).trans_lt ?_
      simpa only [mul_comm (Real.sqrt x) e, mul_assoc, Real.mul_self_sqrt hx.le] using hbound
  have h := hpnt.sub hdiff
  simpa only [sub_zero, sub_div, sub_sub_self] using h

private theorem integral_tendsto
    (hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1)) :
    Tendsto (fun x : ℝ => ∫ t in x..((6/5 : ℝ)*x), Chebyshev.theta t / t^2)
      atTop (nhds (Real.log (6/5))) := by
  let k := Real.log (6/5)
  change Tendsto (fun x : ℝ => ∫ t in x..((6/5 : ℝ)*x), Chebyshev.theta t / t^2) atTop (nhds k)
  have hk : 0 < k := Real.log_pos (by norm_num : (1 : ℝ) < 6/5)
  refine Metric.tendsto_nhds.2 fun e he => ?_
  let δ := e/(2*k)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδk : δ*k = e/2 := by dsimp [δ]; field_simp
  obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hθ δ hδ)
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with x hxR hx
  let y := (6/5 : ℝ)*x
  change dist (∫ t in x..y, Chebyshev.theta t / t^2) k < e
  have hxy : x ≤ y := by dsimp [y]; linarith
  have hy := hx.trans_le hxy
  have hiθ := theta_div_sq_integrable hx hxy
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy]
    refine ContinuousOn.integrableOn_Icc fun t ht => ?_
    have ht0 : t ≠ 0 := (hx.trans_le ht.1).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hlog : (∫ t in x..y, t⁻¹) = k := by
    rw [integral_inv_of_pos hx hy]
    congr 1
    exact (mul_div_cancel_right₀ _ hx.ne')
  have hbounds (t : ℝ) (ht : t ∈ Set.Icc x y) :
      (1 - δ)*t⁻¹ ≤ Chebyshev.theta t / t^2 ∧
      Chebyshev.theta t / t^2 ≤ (1 + δ)*t⁻¹ := by
    have ht0 := hx.trans_le ht.1
    have ht' := hR t (hxR.trans ht.1)
    rw [Real.dist_eq, abs_lt] at ht'
    have hn : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
    rw [show Chebyshev.theta t / t^2 = (Chebyshev.theta t / t)*t⁻¹ by
      simp only [div_eq_mul_inv, pow_two, mul_inv_rev, mul_assoc]]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith [ht'.1]) hn,
      mul_le_mul_of_nonneg_right (by linarith [ht'.2]) hn⟩
  have hl := intervalIntegral.integral_mono_on hxy (hi.const_mul (1 - δ)) hiθ
    (fun t ht => (hbounds t ht).1)
  have hh := intervalIntegral.integral_mono_on hxy hiθ (hi.const_mul (1 + δ))
    (fun t ht => (hbounds t ht).2)
  rw [intervalIntegral.integral_const_mul, hlog] at hl hh
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

/-- The weighted reciprocal sum on the fixed-ratio prime window converges to `log (6/5)`. -/
theorem tendsto_weighted
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1)) {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun B : ℕ => weighted B d) atTop (nhds (Real.log (6/5))) := by
  let x (B : ℕ) : ℝ := (B : ℝ)/d
  let y (B : ℕ) : ℝ := (6/5)*x B
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hx : Tendsto x atTop atTop := by
    simpa only [x, div_eq_mul_inv, mul_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (inv_pos.mpr hd')
  have hy : Tendsto y atTop atTop := hx.const_mul_atTop (by norm_num : (0 : ℝ) < 6/5)
  have hθ := theta_ratio_tendsto hpnt
  have hlim := ((hθ.comp hy).sub (hθ.comp hx)).add ((integral_tendsto hθ).comp hx)
  simp only [Function.comp_apply, sub_self, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop (7 : ℝ))] with B hB
  exact (weighted_eq_abel hB).symm

end QuotientWindowLimit
