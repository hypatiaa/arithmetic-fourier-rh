import SmallDivisorProduct
import Period6Primitive
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Weighted dyadic averages and the moving cutoff used in WO-A1 L3. -/

open MeasureTheory Set
open scoped Interval

noncomputable section

namespace MobiusBand

/-- Iterating these weighted dyadic averages avoids a distributional derivative of
the convolution spline. The original dyadic average is the weight-zero case. -/
def weightedDyadic (j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (1 : ℝ)..2, (y ^ j)⁻¹ * f (x * y)

def iteratedDyadic (j : ℕ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => weightedDyadic j (iteratedDyadic j f n)

private theorem weight_nonneg_le_one (j : ℕ) {y : ℝ} (hy : y ∈ Ioc (1 : ℝ) 2) :
    0 ≤ (y ^ j)⁻¹ ∧ (y ^ j)⁻¹ ≤ 1 := by
  have hpow : 1 ≤ y ^ j := one_le_pow₀ hy.1.le
  exact ⟨by positivity, inv_le_one_of_one_le₀ hpow⟩

private theorem weighted_integrable (j : ℕ) (f : ℝ → ℝ) (x : ℝ)
    (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) :
    IntervalIntegrable (fun y : ℝ ↦ (y ^ j)⁻¹ * f (x * y)) volume 1 2 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  apply Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) (M := B)
  · exact ((measurable_id.pow_const j).inv.mul (hf.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with y hy
    obtain ⟨h₀, h₁⟩ := weight_nonneg_le_one j hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h₀]
    exact (mul_le_mul_of_nonneg_left (hb _) h₀).trans (by nlinarith)

private theorem weighted_measurable (j : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (weightedDyadic j f) := by
  change Measurable (fun x : ℝ ↦ ∫ y in (1 : ℝ)..2, (y ^ j)⁻¹ * f (x * y))
  simp only [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hm : Measurable (fun p : ℝ × ℝ ↦ (p.2 ^ j)⁻¹ * f (p.1 * p.2)) :=
    (measurable_snd.pow_const j).inv.mul (hf.comp (measurable_fst.mul measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem weighted_abs_le (j : ℕ) (f : ℝ → ℝ) (x B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ y ∈ Ioc (1 : ℝ) 2, |f (x * y)| ≤ B) :
    |weightedDyadic j f x| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (1 : ℝ)) (b := 2) (C := B) (f := fun y ↦ (y ^ j)⁻¹ * f (x * y)) (by
    intro y hy
    have hy' : y ∈ Ioc (1 : ℝ) 2 := by
      simpa [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hy
    obtain ⟨h₀, h₁⟩ := weight_nonneg_le_one j hy'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h₀]
    exact (mul_le_mul_of_nonneg_left (hf y hy') h₀).trans (by nlinarith))
  norm_num [Real.norm_eq_abs] at h
  exact h

theorem iteratedDyadic_measurable (j n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (iteratedDyadic j f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact weighted_measurable j ih

theorem iteratedDyadic_abs_le (j n : ℕ) {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) (x : ℝ) : |iteratedDyadic j f n x| ≤ B := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact weighted_abs_le j _ x B hB (fun y _ ↦ ih (x * y))

private theorem iteratedDyadic_succ_right (j n : ℕ) (f : ℝ → ℝ) :
    iteratedDyadic j f (n + 1) = iteratedDyadic j (weightedDyadic j f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change weightedDyadic j (iteratedDyadic j f (n + 1)) =
        weightedDyadic j (iteratedDyadic j (weightedDyadic j f) n)
      rw [ih]

private theorem iteratedDyadic_congr_pos (j n : ℕ) {f g : ℝ → ℝ}
    (h : ∀ x, 0 < x → f x = g x) {x : ℝ} (hx : 0 < x) :
    iteratedDyadic j f n x = iteratedDyadic j g n x := by
  induction n generalizing x with
  | zero => exact h x hx
  | succ n ih =>
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
      dsimp only
      rw [ih (mul_pos hx (zero_lt_one.trans_le hy.1))]

private theorem iteratedDyadic_const_mul (j n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    iteratedDyadic j (fun z ↦ a * f z) n = fun x ↦ a * iteratedDyadic j f n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext x
      simp only [iteratedDyadic, ih, weightedDyadic]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _
      ring

private theorem iteratedDyadic_add (j n : ℕ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbf : ∀ z, |f z| ≤ B) (hbg : ∀ z, |g z| ≤ C) :
    iteratedDyadic j (fun z ↦ f z + g z) n =
      fun x ↦ iteratedDyadic j f n x + iteratedDyadic j g n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext x
      simp only [iteratedDyadic, ih, weightedDyadic, mul_add]
      rw [intervalIntegral.integral_add
        (weighted_integrable j (iteratedDyadic j f n) x (iteratedDyadic_measurable j n hf) hB
          (iteratedDyadic_abs_le j n hB hbf))
        (weighted_integrable j (iteratedDyadic j g n) x (iteratedDyadic_measurable j n hg) hC
          (iteratedDyadic_abs_le j n hC hbg))]

private theorem iteratedDyadic_dilate (j n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    iteratedDyadic j (fun z ↦ f (a * z)) n = fun x ↦ iteratedDyadic j f n (a * x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext x
      simp only [iteratedDyadic, ih, weightedDyadic, mul_assoc]

private theorem iteratedDyadic_mul_variable (j n : ℕ) (f : ℝ → ℝ) :
    (fun x ↦ x * iteratedDyadic j f n x) =
      iteratedDyadic (j + 1) (fun z ↦ z * f z) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext x
      simp only [iteratedDyadic, weightedDyadic]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
      have h := congrFun ih (x * y)
      change (x * y) * iteratedDyadic j f n (x * y) = _ at h
      dsimp only
      rw [← h, pow_succ]
      have hy0 : y ≠ 0 := (zero_lt_one.trans_le hy.1).ne'
      field_simp

private theorem locallyIntegrable_of_bound {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x ↦ by simpa [Real.norm_eq_abs] using hb x))

private theorem intervalIntegrable_of_bound {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr <|
    ((locallyIntegrable_of_bound hf hb).integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc

private def primitive0 (f : ℝ → ℝ) (x : ℝ) := ∫ y in 0..x, f y

private def centeredPrimitive (f : ℝ → ℝ) (x : ℝ) :=
  primitive0 f x - (∫ y in 0..6, primitive0 f y) / 6

private theorem centeredPrimitive_data {f : ℝ → ℝ} (hf : Measurable f)
    (hfper : Function.Periodic f 6) (hmean : (∫ y in 0..6, f y) = 0)
    {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, |f x| ≤ B) :
    Measurable (centeredPrimitive f) ∧ Function.Periodic (centeredPrimitive f) 6 ∧
    (∫ y in 0..6, centeredPrimitive f y) = 0 ∧ ∀ x, |centeredPrimitive f x| ≤ 12 * B := by
  have hfi := intervalIntegrable_of_bound hf hfb
  have hc : Continuous (primitive0 f) := intervalIntegral.continuous_primitive hfi 0
  have hp : Function.Periodic (primitive0 f) 6 := by
    intro x
    unfold primitive0
    rw [hfper.intervalIntegral_add_eq_add 0 x hfi]
    simp [hmean]
  have hb0 (x : ℝ) : |primitive0 f x| ≤ 6 * B := by
    let y := Int.fract (x / 6) * 6
    have hy := Int.fract_div_mul_self_mem_Ico (6 : ℝ) x (by norm_num)
    have heq : x = y + (⌊x / 6⌋ : ℤ) • (6 : ℝ) :=
      (Int.fract_div_mul_self_add_zsmul_eq 6 x (by norm_num)).symm
    rw [heq, (hp.zsmul _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
      (C := B) (f := f) (fun z _ ↦ by simpa [Real.norm_eq_abs] using hfb z)
    have he : |y - 0| ≤ 6 := by rw [sub_zero, abs_of_nonneg hy.1]; exact hy.2.le
    have hh : |primitive0 f y| ≤ B * |y - 0| := by
      simpa [primitive0, Real.norm_eq_abs] using h
    exact hh.trans
      (by rw [mul_comm 6 B]; exact mul_le_mul_of_nonneg_left he hB)
  have hadj : |(∫ y in (0 : ℝ)..6, primitive0 f y) / 6| ≤ 6 * B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 6)
      (C := 6 * B) (f := primitive0 f) (fun z _ ↦ by simpa [Real.norm_eq_abs] using hb0 z)
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).2
    norm_num [Real.norm_eq_abs] at h
    exact h
  refine ⟨hc.measurable.sub measurable_const, fun x ↦ ?_, ?_, fun x ↦ ?_⟩
  · unfold centeredPrimitive
    rw [hp x]
  · unfold centeredPrimitive
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 6) (intervalIntegrable_const),
      intervalIntegral.integral_const]
    norm_num
    ring
  · exact (abs_sub _ _).trans (by linarith [hb0 x, hadj])

private theorem weightedDeriv (j : ℕ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ (z ^ j)⁻¹) (-(j : ℝ) * (y ^ (j + 1))⁻¹) y := by
  have h := hasDerivAt_zpow (-(j : ℤ)) y (Or.inl hy)
  rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by omega] at h
  simpa only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast] using h

private theorem weighted_step {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ y, |f y| ≤ B) (j : ℕ) (x : ℝ) :
    x * weightedDyadic j f x =
      ((2 : ℝ) ^ j)⁻¹ * centeredPrimitive f (2 * x) - centeredPrimitive f x +
        j * weightedDyadic (j + 1) (centeredPrimitive f) x := by
  let G := fun y : ℝ ↦ centeredPrimitive f (x * y)
  let fs := fun y : ℝ ↦ f (x * y)
  let W := fun y : ℝ ↦ (y ^ j)⁻¹
  have hm : Measurable fs := hf.comp (measurable_const.mul measurable_id)
  have hi := intervalIntegrable_of_bound hm (fun y ↦ hb (x * y))
  have heq (y : ℝ) : G y = x * (∫ t in 1..y, fs t) + G 1 := by
    change centeredPrimitive f (x * y) = x * (∫ t in 1..y, f (x * t)) + centeredPrimitive f (x * 1)
    have hs := intervalIntegral.smul_integral_comp_mul_left (a := (1 : ℝ)) (b := y) f x
    rw [smul_eq_mul] at hs
    rw [hs]
    unfold centeredPrimitive primitive0
    have ha := intervalIntegrable_of_bound hf hb
    rw [← intervalIntegral.integral_interval_sub_left (ha 0 (x * y)) (ha 0 (x * 1))]
    ring
  have hacG : AbsolutelyContinuousOnInterval G 1 2 := by
    have h₀ := (hi 1 2).absolutelyContinuousOnInterval_intervalIntegral
       (show (1 : ℝ) ∈ uIcc (1 : ℝ) 2 from left_mem_uIcc)
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ G 1) 1 2 :=
      (contDiff_const.contDiffOn : ContDiffOn ℝ 1 (fun _ : ℝ ↦ G 1) (uIcc (1 : ℝ) 2)).absolutelyContinuousOnInterval
    exact ((h₀.const_mul x).add hc).congr (fun y _ ↦ (heq y).symm)
  have hacW : AbsolutelyContinuousOnInterval W 1 2 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply (contDiff_id.pow j).contDiffOn.inv
    intro y hy
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
    exact pow_ne_zero _ (zero_lt_one.trans_le hy.1).ne'
  have hg' : ∀ᵐ y : ℝ, deriv G y = x * fs y := by
    have hloc : LocallyIntegrable fs volume := locallyIntegrable_of_bound hm (fun y ↦ hb (x * y))
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc]
      with y hy
    have hG := ((hy 1).const_mul x).add_const (G 1)
    have h' : HasDerivAt G (x * fs y) y := by
      convert hG using 1
      funext z
      exact heq z
    exact h'.deriv
  have e₁ : (∫ y in (1 : ℝ)..2, W y * deriv G y) =
      x * weightedDyadic j f x := by
    rw [weightedDyadic, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg'] with y hy _
    rw [hy]
    dsimp [W, fs]
    ring
  have e₂ : (∫ y in (1 : ℝ)..2, deriv W y * G y) =
      -(j : ℝ) * weightedDyadic (j + 1) (centeredPrimitive f) x := by
    rw [weightedDyadic, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
    dsimp [W, G]
    rw [(weightedDeriv j (zero_lt_one.trans_le hy.1).ne').deriv]
    ring
  have h := hacW.integral_mul_deriv_eq_deriv_mul hacG
  rw [e₁, e₂] at h
  simpa [W, G, mul_comm x 2] using h

private theorem weighted_iterate_step {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ y, |f y| ≤ B)
    (hFm : Measurable (centeredPrimitive f))
    {D : ℝ} (hD : 0 ≤ D) (hFb : ∀ y, |centeredPrimitive f y| ≤ D)
    (j r : ℕ) {x : ℝ} (hx : 0 < x) :
    x * iteratedDyadic j f (r + 1) x =
      ((2 : ℝ) ^ j)⁻¹ * iteratedDyadic (j + 1) (centeredPrimitive f) r (2 * x) -
        iteratedDyadic (j + 1) (centeredPrimitive f) r x +
        j * iteratedDyadic (j + 1) (centeredPrimitive f) (r + 1) x := by
  let F := centeredPrimitive f
  let L := fun z : ℝ ↦ ((2 : ℝ) ^ j)⁻¹ * F (2 * z)
  let M := fun z : ℝ ↦ (-1 : ℝ) * F z
  let R := fun z : ℝ ↦ (j : ℝ) * weightedDyadic (j + 1) F z
  have hL : Measurable L :=
    measurable_const.mul (hFm.comp (measurable_const.mul measurable_id))
  have hM : Measurable M := measurable_const.mul hFm
  have hR : Measurable R := measurable_const.mul (weighted_measurable (j + 1) hFm)
  have hLbd (z : ℝ) : |L z| ≤ (|(2 : ℝ) ^ j|⁻¹ * D) := by
    dsimp [L]
    rw [abs_mul, abs_inv]
    exact mul_le_mul_of_nonneg_left (hFb _) (by positivity)
  have hMbd (z : ℝ) : |M z| ≤ D := by simpa [M] using hFb z
  have hRbd (z : ℝ) : |R z| ≤ (j : ℝ) * D := by
    dsimp [R]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ))]
    exact mul_le_mul_of_nonneg_left (weighted_abs_le (j+1) F z D hD (fun y _ ↦ hFb _))
      (by positivity)
  have hLMbd (z : ℝ) : |L z + M z| ≤ |(2 : ℝ)^j|⁻¹ * D + D :=
    (abs_add_le _ _).trans (add_le_add (hLbd z) (hMbd z))
  calc
    _ = x * iteratedDyadic j (weightedDyadic j f) r x := by rw [← iteratedDyadic_succ_right]
    _ = iteratedDyadic (j + 1) (fun z ↦ z * weightedDyadic j f z) r x :=
      congrFun (iteratedDyadic_mul_variable j r (weightedDyadic j f)) x
    _ = iteratedDyadic (j + 1) (fun z ↦ (L z + M z) + R z) r x := by
      apply iteratedDyadic_congr_pos _ _ _ hx
      intro z _
      simpa [L, M, R, ← sub_eq_add_neg] using weighted_step hf hb j z
    _ = iteratedDyadic (j + 1) L r x + iteratedDyadic (j + 1) M r x +
        iteratedDyadic (j + 1) R r x := by
      have h₁ := congrFun (iteratedDyadic_add (j + 1) r
        (f := fun z ↦ L z + M z) (g := R)
        (hL.add hM) hR (by positivity) (by positivity) hLMbd hRbd) x
      have h₂ := congrFun
        (iteratedDyadic_add (j + 1) r hL hM (by positivity) hD hLbd hMbd) x
      rw [h₁, h₂]
    _ = _ := by
      unfold L M R
      rw [iteratedDyadic_const_mul (j+1) r (-1) F]
      simp only [iteratedDyadic_const_mul, iteratedDyadic_dilate, ← iteratedDyadic_succ_right,
        neg_one_mul, sub_eq_add_neg, F]

/-- A mean-zero bounded periodic input gains one inverse power per averaging
step, up to any prescribed number of steps. The constants may depend on the
input, the averaging weight, and the number of powers requested. -/
theorem iteratedDyadic_power_decay (m j : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hper : Function.Periodic f 6) (hmean : (∫ y in 0..6, f y) = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ y, |f y| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, m ≤ r → ∀ x : ℝ, 0 < x →
      |iteratedDyadic j f r x| ≤ C / x ^ m := by
  induction m generalizing j f B with
  | zero =>
      exact ⟨B, hB, fun r _ x _ ↦ by simpa using iteratedDyadic_abs_le j r hB hb x⟩
  | succ m ih =>
      obtain ⟨hFm, hFp, hFa, hFb⟩ := centeredPrimitive_data hf hper hmean hB hb
      obtain ⟨C, hC, hpow⟩ := ih (j + 1) hFm hFp hFa (by positivity : 0 ≤ 12 * B) hFb
      refine ⟨((j : ℝ) + 2) * C, by positivity, ?_⟩
      intro r hr x hx
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have hr' : m ≤ r := by omega
      have h2x : 0 < 2 * x := by positivity
      have h2p : x ^ m ≤ (2 * x) ^ m :=
        pow_le_pow_left₀ hx.le (by linarith) _
      have h2b := (hpow r hr' (2 * x) h2x).trans
        (div_le_div_of_nonneg_left hC (pow_pos hx _) h2p)
      have hxB := hpow r hr' x hx
      have hxB' := hpow (r + 1) (by omega) x hx
      have h₂w : 0 ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ 1 :=
        weight_nonneg_le_one j (by norm_num : (2 : ℝ) ∈ Ioc 1 2)
      have hstep := weighted_iterate_step hf hb hFm (by positivity : 0 ≤ 12 * B) hFb j r hx
      have hleft : |((2 : ℝ) ^ j)⁻¹ *
          iteratedDyadic (j + 1) (centeredPrimitive f) r (2 * x)| ≤ C / x ^ m := by
        rw [abs_mul, abs_of_nonneg h₂w.1]
        exact (mul_le_mul_of_nonneg_left h2b h₂w.1).trans (by
          have hh := mul_le_mul_of_nonneg_right h₂w.2 (by positivity : 0 ≤ C / x ^ m)
          simpa using hh)
      have hright : |(j : ℝ) * iteratedDyadic (j + 1) (centeredPrimitive f) (r + 1) x| ≤
          j * (C / x ^ m) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ))]
        exact mul_le_mul_of_nonneg_left hxB' (by positivity)
      have hprod : x * |iteratedDyadic j f (r + 1) x| ≤ ((j : ℝ) + 2) * C / x ^ m := by
        rw [show x * |iteratedDyadic j f (r + 1) x| =
          |x * iteratedDyadic j f (r + 1) x| by rw [abs_mul, abs_of_nonneg hx.le], hstep]
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hleft hxB))
          hright) |>.trans ?_
        ring_nf
        exact le_rfl
      apply (le_of_mul_le_mul_left · hx)
      calc
        x * |iteratedDyadic j f (r + 1) x| ≤ ((j : ℝ) + 2) * C / x ^ m := hprod
        _ = x * (((j : ℝ) + 2) * C / x ^ (m + 1)) := by
          rw [pow_succ]
          field_simp

/-- The signed period-six remainder at divisor product q, after m averages. -/
def iteratedResidual (m : ℕ) (x q : ℝ) : ℝ :=
  iteratedDyadic 0 rho m (x / q) - iteratedDyadic 0 rho m (x / (2 * q))

theorem iteratedResidual_eq_average (m : ℕ) (x q : ℝ) :
    iteratedResidual m x q =
      iteratedDyadic 0 (fun t ↦ rho (t / q) - rho (t / (2 * q))) m x := by
  let f := fun t : ℝ ↦ rho (q⁻¹ * t)
  let g := fun t : ℝ ↦ rho ((2 * q)⁻¹ * t)
  have hf : Measurable f := measurable_rho.comp (measurable_const.mul measurable_id)
  have hg : Measurable g := measurable_rho.comp (measurable_const.mul measurable_id)
  have havg := congrFun (iteratedDyadic_add 0 m hf hg.neg
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (fun t ↦ abs_rho_le _) (fun t ↦ by simpa [Pi.neg_apply, g] using abs_rho_le ((2 * q)⁻¹ * t))) x
  have hg' : (-g) = (fun t ↦ (-1 : ℝ) * g t) := by
    funext t
    simp
  rw [hg', iteratedDyadic_const_mul] at havg
  rw [show iteratedDyadic 0 f m = fun z ↦ iteratedDyadic 0 rho m (q⁻¹ * z) from
    iteratedDyadic_dilate 0 m q⁻¹ rho,
    show iteratedDyadic 0 g m = fun z ↦ iteratedDyadic 0 rho m ((2 * q)⁻¹ * z) from
    iteratedDyadic_dilate 0 m (2 * q)⁻¹ rho] at havg
  simpa only [iteratedResidual, f, g, inv_mul_eq_div, neg_one_mul, sub_eq_add_neg] using havg.symm

/-- The one-step case of the iterated kernel recovers the explicit primitive
formula with the same endpoint conventions as the single-average decomposition. -/
theorem iteratedResidual_one {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    iteratedResidual 1 x q = q / x *
      (primitive (2 * x / q) - primitive (x / q) -
        2 * (primitive (x / q) - primitive (x / (2 * q)))) := by
  have h (t : ℝ) (ht : t ≠ 0) : iteratedDyadic 0 rho 1 t =
      t⁻¹ * (primitive (t * 2) - primitive t) := by
    simp only [iteratedDyadic, weightedDyadic, pow_zero, inv_one, one_mul]
    rw [intervalIntegral.integral_comp_mul_left _ ht, integral_rho, smul_eq_mul, mul_one]
  rw [iteratedResidual, h _ (by positivity), h _ (by positivity)]
  have e₁ : (x / q) * 2 = 2 * x / q := by ring
  have e₂ : (x / (2 * q)) * 2 = x / q := by ring
  rw [e₁, e₂]
  simp only [inv_div]
  ring

/-- The authentic period-six residual satisfies the requested global decay after
every finite positive number of dyadic averages (including the bounded order-zero case). -/
theorem iteratedResidual_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x q : ℝ, 0 < x → 0 < q →
      |iteratedResidual m x q| ≤ C * min 1 ((q / x) ^ m) := by
  obtain ⟨D, hD, hp⟩ := iteratedDyadic_power_decay m 0 measurable_rho rho_periodic
    integral_rho_one_period (by norm_num : (0 : ℝ) ≤ 2 / 3) abs_rho_le
  let C : ℝ := max (4 / 3) ((1 + (2 : ℝ) ^ m) * D)
  refine ⟨C, by exact (by norm_num : (0 : ℝ) ≤ 4 / 3).trans (le_max_left _ _), ?_⟩
  intro x q hx hq
  rw [mul_min_of_nonneg _ _ (by exact (by norm_num : (0 : ℝ) ≤ 4 / 3).trans (le_max_left _ _))]
  apply le_min
  · rw [mul_one, iteratedResidual]
    have h := add_le_add
      (iteratedDyadic_abs_le 0 m (by norm_num : (0 : ℝ) ≤ 2 / 3) abs_rho_le (x / q))
      (iteratedDyadic_abs_le 0 m (by norm_num : (0 : ℝ) ≤ 2 / 3) abs_rho_le (x / (2*q)))
    exact (abs_sub _ _).trans (h.trans (by norm_num [C]))
  · rw [iteratedResidual]
    have hfirst := hp m le_rfl (x / q) (by positivity : 0 < x / q)
    have hsecond := hp m le_rfl (x / (2*q)) (by positivity : 0 < x / (2*q))
    refine (abs_sub _ _).trans ((add_le_add hfirst hsecond).trans ?_)
    calc
      D / (x / q) ^ m + D / (x / (2 * q)) ^ m =
          ((1 + (2 : ℝ)^m) * D) * (q / x)^m := by
        rw [div_pow, div_pow, mul_pow, div_pow]
        have hx' : x ^ m ≠ 0 := pow_ne_zero _ hx.ne'
        have hq' : q ^ m ≠ 0 := pow_ne_zero _ hq.ne'
        have h2' : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The exact floor cutoff preserves the square-root budget for every averaging order. -/
theorem iterated_cutoff_budget (x : ℝ) (hx : 0 < x) (m : ℕ) :
    (⌊x ^ (1 - 1 / (2 * (m + 1 : ℕ)) : ℝ)⌋₊ : ℝ) ^ (m + 1) / x ^ m ≤
      Real.sqrt x := by
  let p : ℝ := 1 - 1 / (2 * (m + 1 : ℕ))
  let K : ℕ := ⌊x ^ p⌋₊
  change (K : ℝ) ^ (m + 1) / x ^ m ≤ Real.sqrt x
  have hK : (K : ℝ) ≤ x ^ p := Nat.floor_le (by positivity)
  have hp : p * ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 / 2 := by
    dsimp [p]
    push_cast
    field_simp
    ring
  apply (div_le_iff₀ (pow_pos hx m)).2
  calc
    (K : ℝ) ^ (m + 1) ≤ (x ^ p) ^ (m + 1) := pow_le_pow_left₀ (by positivity) hK _
    _ = x ^ (p * ((m + 1 : ℕ) : ℝ)) := (Real.rpow_mul_natCast hx.le p (m + 1)).symm
    _ = Real.sqrt x * x ^ m := by
      rw [hp, Real.rpow_add hx, Real.sqrt_eq_rpow, Real.rpow_natCast, mul_comm]

/-- Specialization of the pinned signed finite product bound at the moving cutoff. -/
theorem iterated_small_product_budget (x : ℝ) (hx : 0 < x) (B m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ a b, a * b ≤ ⌊x ^ (1 - 1 / (2 * (m + 1 : ℕ)) : ℝ)⌋₊ →
      |f a b| ≤ C / x ^ m * ((a * b : ℕ) : ℝ) ^ m) :
    |∑ a ∈ Finset.Icc 1 B, ∑ b ∈ (Finset.Icc 1 B).filter
        (fun b ↦ a * b ≤ ⌊x ^ (1 - 1 / (2 * (m + 1 : ℕ)) : ℝ)⌋₊), f a b| ≤
      ∑ a ∈ Finset.Icc 1 B, C * Real.sqrt x / (a : ℝ) := by
  let K : ℕ := ⌊x ^ (1 - 1 / (2 * (m + 1 : ℕ)) : ℝ)⌋₊
  apply (small_divisor_product_bound B K m (C / x ^ m) (by positivity) f hf).trans
  apply Finset.sum_le_sum
  intro a _
  have hK := iterated_cutoff_budget x hx m
  have h := mul_le_mul_of_nonneg_left hK hC
  rw [show C * ((K : ℝ) ^ (m + 1) / x ^ m) = C / x ^ m * (K : ℝ) ^ (m + 1) by ring] at h
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The actual periodic remainder supplies the power-decay input of the finite
small-product estimate for any real weights bounded by one in magnitude. -/
theorem iterated_residual_small_products (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ (B : ℕ) (c : ℕ → ℝ),
      (∀ n, |c n| ≤ 1) →
      |∑ a ∈ Finset.Icc 1 B, ∑ b ∈ (Finset.Icc 1 B).filter
          (fun b ↦ a * b ≤ ⌊x ^ (1 - 1 / (2 * (m + 1 : ℕ)) : ℝ)⌋₊),
          c a * c b * iteratedResidual m x ((a * b : ℕ) : ℝ)| ≤
        ∑ a ∈ Finset.Icc 1 B, C * Real.sqrt x / (a : ℝ) := by
  obtain ⟨C, hC, h⟩ := iteratedResidual_bound m
  refine ⟨C, hC, fun x hx B c hc ↦ ?_⟩
  apply iterated_small_product_budget x hx B m C hC
  intro a b _
  by_cases hq : a * b = 0
  · simp [hq, iteratedResidual]
    positivity
  have hq' : (0 : ℝ) < ((a*b : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hprod : |c a * c b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hc a) (abs_nonneg _)).trans (by simpa using hc b)
  have hmin := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ((((a*b : ℕ) : ℝ) / x) ^ m)) hC
  rw [abs_mul]
  calc
    |c a * c b| * |iteratedResidual m x ((a * b : ℕ) : ℝ)| ≤
      1 * |iteratedResidual m x ((a * b : ℕ) : ℝ)| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      apply (h x _ hx hq').trans (hmin.trans_eq ?_)
      rw [div_pow]
      ring

theorem finite_harmonic_budget (B : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    (∑ a ∈ Finset.Icc 1 B, D / (a : ℝ)) ≤ D * (1 + Real.log B) := by
  have h : (∑ a ∈ Finset.Icc 1 B, (a : ℝ)⁻¹) ≤ 1 + Real.log B := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log B
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h hD

theorem iterated_residual_small_products_log (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ (B : ℕ) (c : ℕ → ℝ),
      (∀ n, |c n| ≤ 1) →
      |∑ a ∈ Finset.Icc 1 B, ∑ b ∈ (Finset.Icc 1 B).filter
          (fun b ↦ a * b ≤ ⌊x ^ (1 - 1 / (2 * (m + 1 : ℕ)) : ℝ)⌋₊),
          c a * c b * iteratedResidual m x ((a * b : ℕ) : ℝ)| ≤
        C * Real.sqrt x * (1 + Real.log B) := by
  obtain ⟨C, hC, h⟩ := iterated_residual_small_products m
  exact ⟨C, hC, fun x hx B c hc ↦ (h x hx B c hc).trans (finite_harmonic_budget B _ (by positivity))⟩

end MobiusBand

#print axioms MobiusBand.iteratedDyadic_measurable
#print axioms MobiusBand.iteratedDyadic_abs_le
#print axioms MobiusBand.iteratedDyadic_power_decay
#print axioms MobiusBand.iteratedResidual_eq_average
#print axioms MobiusBand.iteratedResidual_one
#print axioms MobiusBand.iteratedResidual_bound
#print axioms MobiusBand.iterated_cutoff_budget
#print axioms MobiusBand.iterated_small_product_budget
#print axioms MobiusBand.iterated_residual_small_products
#print axioms MobiusBand.finite_harmonic_budget
#print axioms MobiusBand.iterated_residual_small_products_log
