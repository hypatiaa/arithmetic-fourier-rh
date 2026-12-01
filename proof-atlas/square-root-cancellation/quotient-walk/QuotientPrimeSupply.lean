import Mathlib.NumberTheory.Chebyshev

open Filter Finset

namespace QuotientPrimeSupply

/-- Primes usable in the family with product `d * p`. -/
def familyPrimes (B d : ℕ) : Finset ℕ :=
  (Ioc (B/d) (6*B/(5*d))).filter fun p => p.Prime ∧ 7 < p

theorem mem_familyPrimes {B d p : ℕ} (hd : 0 < d) : p ∈ familyPrimes B d ↔
    p.Prime ∧ 7 < p ∧ B < d*p ∧ 5*(d*p) ≤ 6*B := by
  rw [familyPrimes, mem_filter, mem_Ioc, Nat.div_lt_iff_lt_mul hd,
    Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 5) hd)]
  rw [Nat.mul_comm p d, show p * (5*d) = 5*(d*p) by ring]
  tauto

private theorem eventually_theta_bounds
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1)) :
    ∀ᶠ x : ℝ in atTop, (9/10 : ℝ)*x ≤ Chebyshev.theta x ∧
      Chebyshev.theta x ≤ (21/20 : ℝ)*x := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [hpnt.eventually_const_lt (by norm_num : (19/20 : ℝ) < 1),
    hpnt.eventually_lt_const (by norm_num : (1 : ℝ) < 21/20),
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ((20 * C)^2)] with x hl hu hx hlarge
  have hsqrt : 20 * C ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hlarge
  have hsmall := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg x)
  rw [Real.mul_self_sqrt hx.le] at hsmall
  have hl' := (lt_div_iff₀ hx).mp hl
  have hu' := (div_lt_iff₀ hx).mp hu
  exact ⟨by linarith [hC x], by linarith [Chebyshev.theta_le_psi x]⟩

private theorem family_log_sum {B d : ℕ} (hx : 7 ≤ (B : ℝ)/d) :
    let x : ℝ := (B : ℝ)/d
    let y : ℝ := (6/5)*x
    ∑ p ∈ familyPrimes B d, Real.log p = Chebyshev.theta y - Chebyshev.theta x := by
  dsimp only
  let x : ℝ := (B : ℝ)/d
  let y : ℝ := (6/5)*x
  change ∑ p ∈ familyPrimes B d, Real.log p = Chebyshev.theta y - Chebyshev.theta x
  have h0 : 0 ≤ x := by dsimp [x]; linarith
  have hxy : x ≤ y := by dsimp [y]; linarith
  have hfloor : ⌊x⌋₊ = B/d := Nat.floor_div_eq_div B d
  have hfloor' : ⌊y⌋₊ = 6*B/(5*d) := by
    change ⌊(6/5 : ℝ) * ((B : ℝ)/d)⌋₊ = _
    rw [show (6/5 : ℝ) * ((B : ℝ)/d) = (((6*B : ℕ) : ℝ) / ((5*d : ℕ) : ℝ)) by
      push_cast; rw [div_mul_div_comm]]
    exact Nat.floor_div_eq_div (6*B) (5*d)
  have h7 : 7 ≤ ⌊x⌋₊ := (Nat.le_floor_iff h0).2 (by exact hx)
  let primesThrough (z : ℝ) := (Ioc 0 ⌊z⌋₊).filter Nat.Prime
  have hsub : primesThrough x ⊆ primesThrough y :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono hxy))
  have hdiff : primesThrough y \ primesThrough x = familyPrimes B d := by
    ext p
    constructor
    · intro hp
      obtain ⟨hy, hnx⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hband, hprime⟩ := mem_filter.mp hy
      obtain ⟨hpos, hupper⟩ := mem_Ioc.mp hband
      have hlower : ⌊x⌋₊ < p := lt_of_not_ge fun hle =>
        hnx (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos, hle⟩, hprime⟩)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hfloor ▸ hlower, hfloor' ▸ hupper⟩,
        hprime, h7.trans_lt hlower⟩
    · intro hp
      obtain ⟨hband, hprime, hpos⟩ := mem_filter.mp hp
      obtain ⟨hlower, hupper⟩ := mem_Ioc.mp hband
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hfloor'.symm ▸ hupper⟩, hprime⟩, ?_⟩
      intro h
      exact (not_le_of_gt (hfloor.symm ▸ hlower : ⌊x⌋₊ < p)) (mem_Ioc.mp (mem_filter.mp h).1).2
  have hsum := sum_sdiff (f := fun p : ℕ => Real.log p) hsub
  rw [hdiff] at hsum
  exact eq_sub_of_add_eq hsum

/-- A Chebyshev prime number theorem supplies a positive proportion of the `B / log B` scale. -/
theorem eventually_card_familyPrimes
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1))
    {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ B : ℕ in atTop, (B : ℝ) / ((d * 40) * Real.log B) ≤ (familyPrimes B d).card := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := by linarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_theta_bounds hpnt)
  have harg : Tendsto (fun B : ℕ => (B : ℝ)/d) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (inv_pos.mpr hdpos)
  filter_upwards [harg.eventually (eventually_ge_atTop (max 7 R))] with B hB
  let x : ℝ := (B : ℝ)/d
  let y : ℝ := (6/5)*x
  have hx7 : 7 ≤ x := (le_max_left _ _).trans hB
  have hxR : R ≤ x := (le_max_right _ _).trans hB
  have hxy : x ≤ y := by dsimp [y]; linarith
  have hyB : y ≤ (B : ℝ) := by
    dsimp [y, x]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hdpos).2
    have hsix : (6/5 : ℝ) ≤ (d : ℝ) := (by norm_num : (6/5 : ℝ) ≤ 2).trans hd'
    simpa only [mul_comm (d : ℝ) (B : ℝ)] using
      mul_le_mul_of_nonneg_right hsix (Nat.cast_nonneg (α := ℝ) B)
  have hlogB : 0 < Real.log (B : ℝ) := by
    apply Real.log_pos
    have h := (le_div_iff₀ hdpos).1 hx7
    linarith
  have hmass := family_log_sum hx7
  have hlow : x/40 ≤ ∑ p ∈ familyPrimes B d, Real.log p := by
    change ∑ p ∈ familyPrimes B d, Real.log p = Chebyshev.theta y - Chebyshev.theta x at hmass
    rw [hmass]
    have hx := (hR x hxR).2
    have hy := (hR y (hxR.trans hxy)).1
    dsimp [y] at hy
    linarith
  have hupp : ∑ p ∈ familyPrimes B d, Real.log p ≤
      ((familyPrimes B d).card : ℝ) * Real.log B := by
    calc
      _ ≤ ∑ _p ∈ familyPrimes B d, Real.log B := by
        refine sum_le_sum fun p hp => ?_
        have hdpos' : 0 < d := by exact_mod_cast hdpos
        obtain ⟨hpp, _, _, hab⟩ := (mem_familyPrimes hdpos').1 hp
        have hpd : (5 : ℝ) * ((d : ℝ)*(p : ℝ)) ≤ 6*(B : ℝ) := by exact_mod_cast hab
        have hpy : (p : ℝ) ≤ y := by
          dsimp [y, x]
          rw [← mul_div_assoc]
          exact (le_div_iff₀ hdpos).2 (by linarith [hpd])
        exact Real.log_le_log (by exact_mod_cast hpp.pos) (hpy.trans hyB)
      _ = _ := by simp
  rw [div_mul_eq_div_div, div_mul_eq_div_div]
  exact (div_le_iff₀ hlogB).2 (hlow.trans hupp)

/-- Both signed quotient families contain enough usable primes for every sufficiently large `B`. -/
theorem eventually_both_families
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1)) :
    ∀ᶠ B : ℕ in atTop,
      (B : ℝ) / (200 * Real.log B) ≤ (familyPrimes B 5).card ∧
      (B : ℝ) / (1400 * Real.log B) ≤ (familyPrimes B 35).card := by
  simpa only [Nat.cast_ofNat, show (5 : ℝ)*40 = 200 by norm_num,
    show (35 : ℝ)*40 = 1400 by norm_num] using
    (eventually_card_familyPrimes hpnt (d := 5) (by decide)).and
      (eventually_card_familyPrimes hpnt (d := 35) (by decide))

end QuotientPrimeSupply
