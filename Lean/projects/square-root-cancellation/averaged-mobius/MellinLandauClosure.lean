import AveragedBandDefinitions
import CrystalBridge
import Verified

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Asymptotics
open scoped Topology

namespace MobiusBand

private theorem measurable_V : Measurable V := by
  have hf : Measurable (fun x : ℝ ↦ (⌊x / 2⌋₊, ⌊x⌋₊)) :=
    (measurable_div_const _ |>.nat_floor).prodMk measurable_id.nat_floor
  exact (measurable_of_countable (fun p : ℕ × ℕ ↦
    ∑ n ∈ Finset.Ioc p.1 p.2, (QuotientInterior.c n : ℝ))).comp hf

private theorem V_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : V x = 0 := by
  simp [V, Nat.floor_eq_zero.mpr hx]

private theorem abs_V_le {x : ℝ} (hx : 0 ≤ x) : |V x| ≤ x := by
  unfold V
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      change |((if n.Coprime 6 then ArithmeticFunction.moebius n else 0 : ℤ) : ℝ)| ≤ 1
      split
      · rw [← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      · norm_num
    _ = ((⌊x⌋₊ - ⌊x / 2⌋₊ : ℕ) : ℝ) := by simp [Nat.card_Ioc]
    _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
    _ ≤ x := Nat.floor_le hx

private theorem cast_V_eq_crystal (x : ℝ) : (V x : ℂ) = Ratioque.CrystalBridge.V x := by
  unfold V Ratioque.CrystalBridge.V Ratioque.CrystalBridge.twistedV
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Ratioque.CrystalBridge.twistedCoeff, QuotientInterior.c]
  have hc : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  change ((if n.Coprime 6 then ArithmeticFunction.moebius n else 0 : ℤ) : ℂ) =
    if n.Coprime 6 then (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      (ArithmeticFunction.moebius n : ℂ) else 0
  split <;> simp [hc]

private def mCoeff (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)
private def mPrefix (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, mCoeff n

private theorem mPrefix_eq_crystal (x : ℝ) : mPrefix x = Ratioque.CrystalBridge.mertens x := by
  unfold mPrefix Ratioque.CrystalBridge.mertens Ratioque.CrystalBridge.twistedMertens
  apply Finset.sum_congr rfl
  intro n _
  have hc : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp [mCoeff, Ratioque.CrystalBridge.twistedCoeff, hc]

private theorem norm_mCoeff_le (n : ℕ) : ‖mCoeff n‖ ≤ 1 := by
  unfold mCoeff
  simpa only [Complex.norm_intCast, Int.cast_abs] using
    (show ((|ArithmeticFunction.moebius n| : ℤ) : ℝ) ≤ 1 by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n)))

private theorem norm_prefix_le (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, mCoeff n‖ ≤ (N : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ ↦ norm_mCoeff_le n
    _ = (N : ℝ) := by simp [Nat.card_Icc]

theorem mertens_eq_averaged_band_scale {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ)) =
      (V x : ℂ) - (V (x / 3) : ℂ) := by
  rw [cast_V_eq_crystal, cast_V_eq_crystal]
  exact (mPrefix_eq_crystal x).trans (Ratioque.CrystalBridge.mertens_eq_V_sub_V_div_three hx)

private theorem integrable_mellin_of_linear {f : ℝ → ℂ} (hf : Measurable f)
    {a D : ℝ} (ha : 0 < a) (hzero : ∀ x < a, f x = 0)
    (hbound : ∀ x > 0, ‖f x‖ ≤ D * x) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent f (-s) := by
  have he (x : ℝ) (hx : 0 < x) :
      x^(-(s.re+1)) * x = x^(-s.re) := by
    calc
      _ = x^(-(s.re+1)) * x^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  have hi : IntegrableOn (fun x : ℝ ↦ D * x^(-s.re)) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul D
  have hboundInt : Integrable ((Set.Ioi a).indicator (fun x : ℝ ↦ D * x^(-s.re))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hi
  have hnot : ∀ᵐ x : ℝ ∂volume, x ≠ a := by rw [ae_iff]; simp
  unfold MellinConvergent
  apply (hboundInt.restrict).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae hnot] with x hx hxa
  have hx' : 0 < x := hx
  by_cases hax : a < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hax), smul_eq_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx',
      show (-s-1).re = -(s.re+1) by simp; ring]
    calc
      _ ≤ x^(-(s.re+1)) * (D*x) :=
        mul_le_mul_of_nonneg_left (hbound x hx') (by positivity)
      _ = D*x^(-s.re) := by rw [← he x hx']; ring
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi a from hax),
      hzero x (lt_of_le_of_ne (le_of_not_gt hax) hxa), smul_zero, norm_zero]

private theorem mellin_supported_one {f : ℝ → ℂ} (hf : ∀ x < 1, f x = 0) (s : ℂ) :
    mellin f (-s) = ∫ x in Set.Ioi (1 : ℝ), f x * (x : ℂ)^(-(s+1)) := by
  have he : (fun x : ℝ ↦ (x : ℂ)^(-s-1) • f x) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (Set.Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ f x * (x : ℂ)^(-(s+1))) := by
    have hnot : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hnot] with x hx
    by_cases h : 1 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), smul_eq_mul, show -s-1=-(s+1) by ring, mul_comm]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (1 : ℝ) from h),
        hf x (lt_of_le_of_ne (le_of_not_gt h) hx), smul_zero]
  unfold mellin
  rw [integral_congr_ae he, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

private theorem mertens_mellin {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * (s * mellin mPrefix (-s)) = 1 := by
  rw [mellin_supported_one (fun x hx ↦ by simp [mPrefix, Nat.floor_eq_zero.mpr hx])]
  have hcount : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, mCoeff n) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ)^(1 : ℝ)) := by
    apply IsBigO.of_bound 1
    exact Filter.Eventually.of_forall fun n ↦ by
      simpa using norm_prefix_le n
  have hconv : LSeriesSummable mCoeff s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have he := LSeries_eq_mul_integral mCoeff (by norm_num : (0 : ℝ) ≤ 1) hs hconv hcount
  unfold mPrefix
  rw [← he, ← LSeries_one_eq_riemannZeta hs]
  exact LSeries_one_mul_Lseries_moebius hs

private theorem band_mellin_convergent {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (fun x ↦ (V x : ℂ)) (-s) :=
  integrable_mellin_of_linear (D := 1) (Complex.continuous_ofReal.measurable.comp measurable_V)
    zero_lt_one (fun _ h ↦ by simp [V_eq_zero_of_lt_one h]) (fun x hx ↦ by
      simpa [Real.norm_eq_abs] using abs_V_le hx.le) hs

private theorem threeEuler_ne {s : ℂ} (hs : 0 < s.re) : 1 - (3 : ℂ)^(-s) ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  have hn : ‖(3 : ℂ)^(-s)‖ = (3 : ℝ)^(-s.re) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3) (-s)
  rw [norm_one, hn] at he
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) (neg_neg_of_pos hs)).ne he.symm

theorem mobius_band_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (fun x ↦ (V x : ℂ)) (-s) =
      1 / (s * (1 - (3 : ℂ)^(-s)) * riemannZeta s) := by
  let F : ℝ → ℂ := fun x ↦ (V x : ℂ)
  have hconv : MellinConvergent F (-s) := band_mellin_convergent hs
  have h3 : (0 : ℝ) < (3 : ℝ)⁻¹ := by norm_num
  have hF3 : MellinConvergent (fun x ↦ F (x * (3 : ℝ)⁻¹)) (-s) := by
    simpa only [mul_comm] using (MellinConvergent.comp_mul_left h3).mpr hconv
  have hm : mellin mPrefix (-s) = (1 - (3 : ℂ)^(-s)) * mellin F (-s) := by
    calc
      _ = mellin (fun x ↦ F x - F (x * (3 : ℝ)⁻¹)) (-s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change (x : ℂ)^(-s-1) • mPrefix x = (x : ℂ)^(-s-1) • (F x - F (x * (3 : ℝ)⁻¹))
        rw [← div_eq_mul_inv]
        congr 1
        exact mertens_eq_averaged_band_scale (Set.mem_Ioi.mp hx).le
      _ = mellin F (-s) - mellin (fun x ↦ F (x * (3 : ℝ)⁻¹)) (-s) :=
        (hasMellin_sub hconv hF3).2
      _ = _ := by
        rw [mellin_comp_mul_right F (-s) h3, neg_neg, Complex.ofReal_inv]
        norm_num only [Complex.ofReal_ofNat]
        have harg : (3 : ℂ).arg ≠ Real.pi := by
          change ((3 : ℝ) : ℂ).arg ≠ Real.pi
          rw [Complex.arg_ofReal_of_nonneg (by norm_num)]
          exact Real.pi_ne_zero.symm
        rw [one_div]
        rw [Complex.inv_cpow 3 s harg]
        rw [← Complex.cpow_neg, smul_eq_mul]
        ring
  have h := mertens_mellin hs
  rw [hm] at h
  change mellin F (-s) = _
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by intro e; norm_num [e] at hs)
    (threeEuler_ne (zero_lt_one.trans hs))) (riemannZeta_ne_zero_of_one_le_re hs.le))).mpr
  linear_combination h

/-- The normalized average of the band is integration over the fixed unit interval. -/
theorem U_eq_unit_interval (x : ℝ) : U x = ∫ y in (1:ℝ)..2, V (x*y) := by
  by_cases hx : x = 0
  · subst x
    simp [U, V_eq_zero_of_lt_one (by norm_num : (0:ℝ) < 1)]
  · rw [intervalIntegral.integral_comp_mul_left V hx]
    unfold U
    simp only [mul_one, mul_comm x 2, smul_eq_mul, div_eq_mul_inv]
    ring

private abbrev unitMeasure : Measure ℝ := volume.restrict (Set.Ioc 1 2)
private abbrev positiveMeasure : Measure ℝ := volume.restrict (Set.Ioi 0)

private theorem U_eq_setIntegral (x : ℝ) : U x = ∫ y, V (x*y) ∂unitMeasure := by
  rw [U_eq_unit_interval, intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]

private theorem U_measurable : Measurable U := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ V (p.1*p.2)) :=
    measurable_V.comp (measurable_fst.mul measurable_snd)
  have he := (hm.stronglyMeasurable.integral_prod_right' (ν := unitMeasure)).measurable
  exact (funext U_eq_setIntegral) ▸ he

private theorem U_eq_zero_of_lt_half {x : ℝ} (hx : x < 1/2) : U x = 0 := by
  rw [U_eq_setIntegral]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  apply V_eq_zero_of_lt_one
  rcases le_or_gt x 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by linarith [hy.1])).trans_lt zero_lt_one
  · calc
      x*y ≤ x*2 := mul_le_mul_of_nonneg_left hy.2 h.le
      _ < 1 := by linarith

private theorem abs_U_le {x : ℝ} (hx : 0 ≤ x) : |U x| ≤ 2*x := by
  rw [U_eq_setIntegral, ← Real.norm_eq_abs]
  have he : ∀ᵐ y ∂unitMeasure, ‖V (x*y)‖ ≤ 2*x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs]
    have hy0 : 0 ≤ y := by linarith [hy.1]
    exact (abs_V_le (mul_nonneg hx hy0)).trans (by nlinarith [mul_nonneg hx (sub_nonneg.mpr hy.2)])
  have hnorm := norm_integral_le_of_norm_le_const he
  norm_num [unitMeasure, MeasureTheory.measureReal_def, Measure.restrict_apply MeasurableSet.univ] at hnorm
  simpa only [Real.norm_eq_abs] using hnorm

def dyadicMellinMultiplier (s : ℂ) : ℂ := ((2 : ℂ)^(s+1)-1)/(s+1)

private theorem dyadic_integral {s : ℂ} (hs : -1 < s.re) :
    (∫ y : ℝ, (y : ℂ)^s ∂unitMeasure) = dyadicMellinMultiplier s := by
  rw [show (∫ y : ℝ, (y : ℂ)^s ∂unitMeasure) = ∫ y : ℝ in (1:ℝ)..2, (y : ℂ)^s by
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)],
    integral_cpow (Or.inl hs)]
  simp [dyadicMellinMultiplier]

private theorem mellin_fubini_integrable {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ)^(-s-1) * (V (p.1*p.2) : ℂ))
      (positiveMeasure.prod unitMeasure) := by
  let g : ℝ → ℝ := (Set.Ioi (1/2 : ℝ)).indicator (fun x ↦ 2*x^(-s.re))
  have hi : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul 2)
  have hmp : Measurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ)^(-s-1)) := by fun_prop
  have hmv : Measurable (fun p : ℝ × ℝ ↦ (V (p.1*p.2) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_V.comp (measurable_fst.mul measurable_snd))
  refine ((hi.restrict (s := Set.Ioi (0:ℝ))).comp_fst unitMeasure).mono'
    (hmp.mul hmv).aestronglyMeasurable ?_
  have hnot : ∀ᵐ x : ℝ ∂volume, x ≠ 1/2 := by rw [ae_iff]; simp
  have hp : ∀ᵐ p : ℝ × ℝ ∂positiveMeasure.prod unitMeasure,
      p ∈ (Set.Ioi 0 \ {1/2}) ×ˢ Set.Ioc 1 2 := by
    apply (ae_prod_mem_iff_ae_ae_mem
      ((measurableSet_Ioi.diff (measurableSet_singleton _)).prod measurableSet_Ioc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hnot] with x hx hxa
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact ⟨⟨hx,hxa⟩,hy⟩
  filter_upwards [hp] with p hp
  obtain ⟨⟨hx, hxa⟩, hy⟩ := hp
  have hx' : 0 < p.1 := hx
  have hy' : 0 < p.2 := one_pos.trans hy.1
  by_cases hh : 1/2 < p.1
  · change ‖(p.1 : ℂ)^(-s-1) * (V (p.1*p.2) : ℂ)‖ ≤ g p.1
    unfold g
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hh), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.norm_real, Real.norm_eq_abs,
      show (-s-1).re = -(s.re+1) by simp; ring]
    calc
      _ ≤ p.1^(-(s.re+1)) * (2*p.1) :=
        mul_le_mul_of_nonneg_left ((abs_V_le (mul_nonneg hx'.le hy'.le)).trans
          (by nlinarith [mul_nonneg hx'.le (sub_nonneg.mpr hy.2)])) (by positivity)
      _ = _ := by
        rw [mul_left_comm]
        congr 1
        calc
          _ = p.1^(-(s.re+1)) * p.1^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx']; congr 1; ring
  · have hd : p.1 < 1/2 := lt_of_le_of_ne (le_of_not_gt hh) hxa
    have hxy : p.1*p.2 < 1 := by nlinarith [mul_nonneg hx'.le (sub_nonneg.mpr hy.2)]
    change ‖(p.1 : ℂ)^(-s-1) * (V (p.1*p.2) : ℂ)‖ ≤ g p.1
    unfold g
    rw [Set.indicator_of_notMem (show p.1 ∉ Set.Ioi (1/2:ℝ) from hh), V_eq_zero_of_lt_one hxy]
    simp

theorem averaged_mobius_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (fun x ↦ (U x : ℂ)) (-s) =
      dyadicMellinMultiplier s / (s * (1 - (3 : ℂ)^(-s)) * riemannZeta s) := by
  let F : ℝ → ℂ := fun x ↦ (V x : ℂ)
  change (∫ x : ℝ, (x : ℂ)^(-s-1) * (U x : ℂ) ∂positiveMeasure) = _
  calc
    _ = ∫ x : ℝ, ∫ y : ℝ, (x : ℂ)^(-s-1) * F (x*y) ∂unitMeasure ∂positiveMeasure := by
      simp_rw [U_eq_setIntegral, ← integral_complex_ofReal, integral_const_mul, F]
    _ = ∫ y : ℝ, ∫ x : ℝ, (x : ℂ)^(-s-1) * F (x*y) ∂positiveMeasure ∂unitMeasure :=
      integral_integral_swap (mellin_fubini_integrable hs)
    _ = ∫ y : ℝ, (y : ℂ)^s * mellin F (-s) ∂unitMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy' : 0 < y := one_pos.trans hy.1
      change mellin (fun x : ℝ ↦ F (x*y)) (-s) = _
      rw [mellin_comp_mul_right F (-s) hy', neg_neg, smul_eq_mul]
    _ = _ := by
      rw [integral_mul_const, dyadic_integral (by linarith), show F = (fun x ↦ (V x : ℂ)) from rfl,
        mobius_band_mellin hs]
      ring

open RHConnections.PoleCompensation RHConnections.PrimeErrorLaplace
  RHConnections.PositiveSummatory

/-- Rescaling sends the support threshold (1/2) to (1), so the positive
Laplace extension handles the full transform without a compact correction. -/
private def scaledU (x : ℝ) : ℝ := U (x/2)

private def averagedEuler (s : ℂ) : ℂ :=
  (1/2:ℂ)^s * dyadicMellinMultiplier s / (1 - (3:ℂ)^(-s))

private theorem averagedEuler_integral {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (scaledU x : ℂ)*(x : ℂ)^(-(s+1))) (Set.Ioi 1) ∧
    (∫ x : ℝ in Set.Ioi 1, (scaledU x : ℂ)*(x : ℂ)^(-(s+1))) =
      (averagedEuler s * ((s-1)/regularizedZeta s))/s := by
  have hzero (x : ℝ) (hx : x < 1) : scaledU x = 0 :=
    U_eq_zero_of_lt_half (by linarith)
  have hc := integrable_mellin_of_linear (f := fun x ↦ (scaledU x : ℂ)) (a := 1) (D := 1)
    (Complex.continuous_ofReal.measurable.comp (U_measurable.comp (measurable_div_const 2)))
    zero_lt_one (fun x hx ↦ by simp [hzero x hx]) (fun x hx ↦ by
      have hi := abs_U_le (x := x/2) (by positivity)
      rw [show 2*(x/2)=x by ring] at hi
      simpa [scaledU, Real.norm_eq_abs] using hi) hs
  constructor
  · unfold MellinConvergent at hc
    have h' := hc.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    simpa only [smul_eq_mul, show -s-1=-(s+1) by ring, mul_comm] using h'
  · rw [← mellin_supported_one (fun x hx ↦ by simp [hzero x hx])]
    have he : (fun x : ℝ ↦ (scaledU x : ℂ)) = (fun x : ℝ ↦ (U (x*(1/2)) : ℂ)) := by
      funext x
      congr 1
      unfold scaledU
      congr 1
      ring
    rw [he, mellin_comp_mul_right (fun x ↦ (U x : ℂ)) _ (by norm_num : (0:ℝ) < 1/2), neg_neg,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      averaged_mobius_mellin hs]
    have hs1 : s ≠ 1 := by intro e; norm_num [e] at hs
    have hs0 : s ≠ 0 := by intro e; norm_num [e] at hs
    have hζ := riemannZeta_ne_zero_of_one_le_re hs.le
    have h3 := threeEuler_ne (zero_lt_one.trans hs)
    rw [(regularizedZeta_germ hs1).eq_of_nhds]
    unfold averagedEuler
    field_simp

private theorem const_cpow_analytic {a : ℂ} (ha : a ≠ 0) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ a^z) s := by
  simp_rw [Complex.cpow_def_of_ne_zero ha]
  exact (analyticAt_const.mul analyticAt_id).cexp'

private theorem dyadicMellinMultiplier_analytic {s : ℂ} (hs : -1 < s.re) :
    AnalyticAt ℂ dyadicMellinMultiplier s := by
  have hs1 : s+1 ≠ 0 := by intro e; have he := congrArg Complex.re e; simp at he; linarith
  have ha := const_cpow_analytic (a := 2) (by norm_num) (s+1)
  have hb : AnalyticAt ℂ (fun z : ℂ ↦ z+1) s := analyticAt_id.add analyticAt_const
  exact ((ha.comp (f := fun z : ℂ ↦ z+1) hb).sub analyticAt_const).div hb hs1

private theorem averagedEuler_analytic {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ averagedEuler s := by
  have h3 := const_cpow_analytic (a := 3) (by norm_num) (-s)
  have hneg : AnalyticAt ℂ (fun z : ℂ ↦ -z) s := analyticAt_id.neg
  exact ((const_cpow_analytic (by norm_num) s).mul
    (dyadicMellinMultiplier_analytic (by linarith))).div
    (analyticAt_const.sub (h3.comp (f := fun z : ℂ ↦ -z) hneg))
    (threeEuler_ne hs)

private theorem dyadicMellinMultiplier_ne {s : ℂ} (hs : -1 < s.re) :
    dyadicMellinMultiplier s ≠ 0 := by
  have hs1 : s+1 ≠ 0 := by intro e; have he := congrArg Complex.re e; simp at he; linarith
  apply div_ne_zero _ hs1
  intro e
  have he := congrArg norm (sub_eq_zero.mp e)
  have hn : ‖(2 : ℂ)^(s+1)‖ = (2 : ℝ)^(s.re+1) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) (s+1)
  rw [hn, norm_one] at he
  exact (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (by linarith)).ne he.symm

private theorem averagedEuler_ne {s : ℂ} (hs : 0 < s.re) : averagedEuler s ≠ 0 := by
  unfold averagedEuler
  exact div_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
    (dyadicMellinMultiplier_ne (by linarith))) (threeEuler_ne hs)

private theorem global_scaledU_majorant {a C X : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hX : 1 ≤ X) (hU : ∀ x ≥ X, U x ≤ C*x^a) :
    ∃ K : ℝ, ∀ x > 1, 0 ≤ -1 * scaledU x * x^(-a)+K := by
  let K := C+2*X
  have hk : C ≤ K := by unfold K; linarith
  refine ⟨K, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans hx
  have he : scaledU x ≤ K*x^a := by
    by_cases h : X ≤ x/2
    · have hp := Real.rpow_le_rpow (by positivity : 0 ≤ x/2)
        (by linarith : x/2 ≤ x) ha
      exact (hU (x/2) h).trans
        ((mul_le_mul_of_nonneg_left hp hC).trans
          (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hx0.le _)))
    · have hb := abs_U_le (x := x/2) (by positivity)
      have hux := (le_abs_self _).trans hb
      have hp : 1 ≤ x^a := Real.one_le_rpow hx.le ha
      have hk0 : 0 ≤ K := hC.trans hk
      have hxX : x ≤ K := by dsimp [K]; linarith
      exact hux.trans (by linarith [hxX.trans (le_mul_of_one_le_right hk0 hp)])
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv]
  have hp := Real.rpow_pos_of_pos hx0 a
  have hd := (div_le_iff₀ hp).mpr he
  ring_nf at hd ⊢
  linarith

/-- The one-sided Landau continuation uses the exact averaged transform. The
identity theorem forces zeta to be zero-free to the right of the power bound. -/
theorem zero_free_of_one_sided_averaged_mellin {a C X : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hC : 0 ≤ C) (hX : 1 ≤ X)
    (hU : ∀ x ≥ X, U x ≤ C*x^a) :
    ∀ s : ℂ, a < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨K,hK⟩ := global_scaledU_majorant ha hC hX hU
  let G : ℂ → ℂ := fun s ↦ averagedEuler s*((s-1)/regularizedZeta s)
  have hG (b : ℝ) (hb : 0 < b) : AnalyticAt ℂ G (b:ℂ) := by
    have hb' : 0 < (b:ℂ).re := by simpa using hb
    exact (averagedEuler_analytic hb').mul
      ((analyticAt_id.sub analyticAt_const).div (regularizedZeta_analytic _)
        (regularized_zeta_ne_zero_positive_real hb))
  have hMeas : Measurable scaledU := U_measurable.comp (measurable_div_const 2)
  obtain ⟨A,hA,hEq⟩ := signed_power_mellin_extension (G := G) hMeas hG
    (fun _ hs ↦ averagedEuler_integral hs) ha ha1 (Or.inr rfl) hK
  let H : Set ℂ := {s | a < s.re}
  let P : ℂ → ℂ := fun s ↦ regularizedZeta s * A s
  let R : ℂ → ℂ := fun s ↦ (s-1) * averagedEuler s
  have hP : AnalyticOnNhd ℂ P H := fun s hs ↦ (regularizedZeta_analytic _).mul (hA s hs)
  have hR : AnalyticOnNhd ℂ R H := fun s hs ↦
    (analyticAt_id.sub analyticAt_const).mul (averagedEuler_analytic (ha.trans_lt hs))
  have h2 : (2:ℂ) ∈ H := by change a < (2:ℂ).re; norm_num; linarith
  have hnear : P =ᶠ[𝓝 (2:ℂ)] R := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (2:ℂ).re by norm_num)] with s hs
    have hs1 : s ≠ 1 := by intro e; change 1 < s.re at hs; norm_num [e] at hs
    have hReg : regularizedZeta s ≠ 0 := by
      rw [(regularizedZeta_germ hs1).eq_of_nhds]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs.le)
    dsimp [P,R]
    rw [hEq s hs]
    dsimp [G]
    field_simp
  have hAll := hP.eqOn_of_preconnected_of_eventuallyEq hR
    (convex_halfSpace_re_gt a).isPreconnected h2 hnear
  intro s hs hz
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hz
  have hh := hAll (show s ∈ H from hs)
  change regularizedZeta s * A s = (s-1)*averagedEuler s at hh
  rw [(regularizedZeta_germ hs1).eq_of_nhds, hz, mul_zero, zero_mul] at hh
  exact (mul_ne_zero (sub_ne_zero.mpr hs1) (averagedEuler_ne (ha.trans_lt hs))) hh.symm

/-- A uniform one-sided bound for the actual averaged band at all square-root
exponents implies Mathlib's Riemann hypothesis. -/
theorem riemannHypothesis_of_one_sided_averaged_mobius
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 8 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → U x ≤ C * x^(1/2+ε)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_right_zero_free
  intro s hs
  let ε : ℝ := min (1/4) ((s.re-1/2)/2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hε2 : ε ≤ (s.re-1/2)/2 := min_le_right _ _
  obtain ⟨C,hC,X,hX,hU⟩ := h ε hε
  exact zero_free_of_one_sided_averaged_mellin (a := 1/2+ε) (by linarith) (by linarith)
    hC.le (by linarith) hU s (by linarith)

end MobiusBand
