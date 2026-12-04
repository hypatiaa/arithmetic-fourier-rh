import PartVIProp46_2_Theta
import PartVIProp46_2_ThreeLines
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.Chebyshev

/-!
# Proposition 46.2 — Pólya–Vinogradov, Jacobi Reciprocity Sum, Mean-Square, and Eq. `(108)`

Implements the second analytic half of Baiying Liu's `Proposition 46.2`
(`arXiv:2611.38136v1`, pp. 548–549, eq. `(108)`, `Montgomery–Vaughan [52]` Thm 9.18)
additively on top of `PartVIProp46_2_Theta`:

1. **Section A:** Elementary Pólya–Vinogradov bound for primitive and non-principal
   Dirichlet characters (`polya_vinogradov_primitive`, `polya_vinogradov_nonprincipal`).
2. **Section B:** `oddPart`, `jacobiDirichletChar`, mod-8 character orthogonality,
   non-principality of `η * jacobiDirichletChar` for non-square odd moduli, and
   `jacobi_sum_mod_eight_bound`.
3. **Section C:** Mean-square theta bound `sum_sq_jacobiTheta_le` and integrated
   Cauchy–Schwarz sum `sum_liuJ_primes_le` (`eq. (108)`).

Prepared for `saphir` (Vision seat).
-/

noncomputable section

namespace RHAssembly.PartVI.Prop46_2

open Complex Real MeasureTheory Set Finset Filter Topology ArithmeticFunction DirichletCharacter
open ZMod AddChar
open RHAssembly RHAssembly.LiuSpine RHAssembly.PartVI RHAssembly.PartVI.AnalyticBridge
open scoped Classical

/-! ### Section A: Pólya–Vinogradov (`[52, Thm 9.18]`) -/

private lemma four_pow_card_le_four_mul_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (4 : ℝ) ^ S.card ≤ 4 * ∏ p ∈ S, (p : ℝ) := by
  let S0 : Finset ℕ := S \ {2, 3}
  have hS0_sub : S0 ⊆ S := Finset.sdiff_subset
  have hS0_ge : ∀ p ∈ S0, (4 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    have hpS : p ∈ S := hS0_sub hp
    have hpP : p.Prime := hS p hpS
    have hp_ne2 : p ≠ 2 := fun h => by simp [S0, h] at hp
    have hp_ne3 : p ≠ 3 := fun h => by simp [S0, h] at hp
    have hp5 : 5 ≤ p := by
      have hp2 := hpP.two_le
      by_contra hlt
      push Not at hlt
      have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl | rfl
      · exact hp_ne2 rfl
      · exact hp_ne3 rfl
      · exact (by decide : ¬ Nat.Prime 4) hpP
    exact_mod_cast (by omega : 4 ≤ p)
  have hS0_pow : (4 : ℝ) ^ S0.card ≤ ∏ p ∈ S0, (p : ℝ) := by
    calc
      (4 : ℝ) ^ S0.card = ∏ _p ∈ S0, (4 : ℝ) := by rw [Finset.prod_const, Finset.card_eq_sum_ones]
      _ ≤ ∏ p ∈ S0, (p : ℝ) := by gcongr with p hp; exact hS0_ge p hp
  let S23 : Finset ℕ := S ∩ {2, 3}
  have hdisj : Disjoint S0 S23 := disjoint_sdiff_self_left.mono_right Finset.inter_subset_right
  have hunion : S0 ∪ S23 = S := Finset.sdiff_union_inter S {2, 3}
  have hcard : S.card = S0.card + S23.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hprod : ∏ p ∈ S, (p : ℝ) = (∏ p ∈ S0, (p : ℝ)) * ∏ p ∈ S23, (p : ℝ) := by
    rw [← hunion, Finset.prod_union hdisj]
  have h23 : (4 : ℝ) ^ S23.card ≤ 4 * ∏ p ∈ S23, (p : ℝ) := by
    by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S
    · have hset : S23 = ({2, 3} : Finset ℕ) := by
        ext x; simp [S23, h2, h3]
      rw [hset]
      norm_num
    · have hset : S23 = ({2} : Finset ℕ) := by
        ext x; simp [S23, h2, h3]
      rw [hset]
      norm_num
    · have hset : S23 = ({3} : Finset ℕ) := by
        ext x; simp [S23, h2, h3]
      rw [hset]
      norm_num
    · have hset : S23 = ∅ := by
        ext x; simp [S23, h2, h3]
      rw [hset]
      norm_num
  rw [hcard, pow_add, hprod]
  calc
    (4 : ℝ) ^ S0.card * (4 : ℝ) ^ S23.card
        ≤ (∏ p ∈ S0, (p : ℝ)) * (4 * ∏ p ∈ S23, (p : ℝ)) := by
          gcongr
    _ = 4 * ((∏ p ∈ S0, (p : ℝ)) * ∏ p ∈ S23, (p : ℝ)) := by ring

lemma card_divisors_le_two_sqrt_of_squarefree {R : ℕ} (hR0 : 0 < R) (hR : Squarefree R) :
    (R.divisors.card : ℝ) ≤ 2 * Real.sqrt R := by
  have hinj : Set.InjOn Nat.primeFactors (R.divisors : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hd1_dvd : d₁ ∣ R := (Nat.mem_divisors.mp hd₁).1
    have hd2_dvd : d₂ ∣ R := (Nat.mem_divisors.mp hd₂).1
    have hsf1 : Squarefree d₁ := hR.squarefree_of_dvd hd1_dvd
    have hsf2 : Squarefree d₂ := hR.squarefree_of_dvd hd2_dvd
    rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2, heq]
  have himg : ∀ d ∈ R.divisors, d.primeFactors ∈ R.primeFactors.powerset := by
    intro d hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hR0.ne'
  have hcard_le : R.divisors.card ≤ 2 ^ R.primeFactors.card := by
    simpa [Finset.card_powerset] using Finset.card_le_card_of_injOn Nat.primeFactors himg hinj
  have hsq : ((R.divisors.card : ℝ)) ^ 2 ≤ (2 * Real.sqrt R) ^ 2 := by
    have h1 : (R.divisors.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ R.primeFactors.card) ^ 2 := by
      have hcard_r : (R.divisors.card : ℝ) ≤ (2 : ℝ) ^ R.primeFactors.card := by
        exact_mod_cast hcard_le
      gcongr
    have h2 : ((2 : ℝ) ^ R.primeFactors.card) ^ 2 = (4 : ℝ) ^ R.primeFactors.card := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h3 : (4 : ℝ) ^ R.primeFactors.card ≤ 4 * (R : ℝ) := by
      have hprod_R : ∏ p ∈ R.primeFactors, (p : ℝ) = (R : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hR]
      rw [← hprod_R]
      exact four_pow_card_le_four_mul_prod_primes R.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    have h4 : (2 * Real.sqrt R) ^ 2 = 4 * (R : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg R)]; norm_num
    linarith
  nlinarith [Real.sqrt_nonneg R]

private lemma harmonic_sum_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ)) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log (k + 1 : ℕ) - Real.log k := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [hsub] at hlog
      linarith
    push_cast at hstep ⊢
    linarith

private lemma norm_exp_two_mul_I_sub_one {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Complex.exp ((2 * θ : ℝ) * Complex.I) ≠ 1 ∧
      ‖Complex.exp ((2 * θ : ℝ) * Complex.I) - 1‖ = 2 * Real.sin θ := by
  have hid : Complex.exp ((2 * θ : ℝ) * Complex.I) - 1 =
      Complex.exp ((θ : ℝ) * Complex.I) * ((2 : ℂ) * Complex.I * (Real.sin θ : ℂ)) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
    have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    rw [hcos, hsin]
    push_cast
    linear_combination -(2 * Complex.sin ↑θ ^ 2) * Complex.I_sq
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hnorm : ‖Complex.exp ((2 * θ : ℝ) * Complex.I) - 1‖ = 2 * Real.sin θ := by
    rw [hid, norm_mul, norm_mul, norm_mul]
    have h1 : ‖Complex.exp ((θ : ℝ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I θ
    rw [h1, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
    ring
  refine ⟨fun h => ?_, hnorm⟩
  rw [h, sub_self, norm_zero] at hnorm
  linarith

private lemma norm_geom_Icc_le_inv_sin {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (N : ℕ) :
    ‖∑ d ∈ Finset.Icc 1 N, Complex.exp ((2 * θ : ℝ) * Complex.I) ^ d‖ ≤ (Real.sin θ)⁻¹ := by
  set ζ : ℂ := Complex.exp ((2 * θ : ℝ) * Complex.I)
  obtain ⟨hζ_ne, hζ_norm⟩ := norm_exp_two_mul_I_sub_one hθ0 hθπ
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h_sum_eq : ∑ d ∈ Finset.Icc 1 N, ζ ^ d = ζ * ∑ j ∈ Finset.range N, ζ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d - 1)
      (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
      (fun d₁ hd₁ d₂ hd₂ h => by
        have h1 := Finset.mem_Icc.mp hd₁
        have h2 := Finset.mem_Icc.mp hd₂
        omega)
      (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      (fun d hd => by
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [← pow_succ', Nat.sub_add_cancel hd1])
  rw [h_sum_eq, geom_sum_eq hζ_ne, norm_mul, norm_div]
  have hζ1 : ‖ζ‖ = 1 := by simpa [ζ, mul_comm] using Complex.norm_exp_ofReal_mul_I (2 * θ)
  have hnum : ‖ζ ^ N - 1‖ ≤ 2 := by
    calc
      ‖ζ ^ N - 1‖ ≤ ‖ζ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ζ‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hζ1, one_pow]; norm_num
  rw [hζ1, one_mul, hζ_norm]
  rw [div_le_iff₀ (by positivity)]
  calc
    ‖ζ ^ N - 1‖ ≤ 2 := hnum
    _ = (Real.sin θ)⁻¹ * (2 * Real.sin θ) := by field_simp [hsin_pos.ne']

theorem polya_vinogradov_primitive {f : ℕ} [NeZero f] (hf : 1 < f)
    {Φ₀ : DirichletCharacter ℂ f} (hΦ₀ : Φ₀.IsPrimitive) (N : ℕ) :
    ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖ ≤ Real.sqrt f * (1 + Real.log f) := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := by positivity
  let G : ℂ := gaussSum (Φ₀⁻¹) (stdAddChar : AddChar (ZMod f) ℂ)
  have hΦi_prim : (Φ₀⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
    exact hΦ₀
  have hG_sq : ‖G‖ ^ 2 = (f : ℝ) := norm_gaussSum_sq_of_isPrimitive hΦi_prim
  have hG_norm : ‖G‖ = Real.sqrt f := by
    rw [← Real.sqrt_sq (norm_nonneg G), hG_sq]
  have hG_pos : 0 < ‖G‖ := by rw [hG_norm]; exact Real.sqrt_pos.mpr hf_pos
  have h_mul_eq : ∀ d : ℕ, G * Φ₀ (d : ZMod f) =
      ∑ k : ZMod f, Φ₀⁻¹ k * ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k)) := by
    intro d
    have hg := _root_.gaussSum_mulShift_of_isPrimitive (stdAddChar : AddChar (ZMod f) ℂ)
      hΦi_prim (d : ZMod f)
    rw [inv_inv] at hg
    calc
      G * Φ₀ (d : ZMod f) = Φ₀ (d : ZMod f) * G := mul_comm _ _
      _ = gaussSum (Φ₀⁻¹) ((stdAddChar : AddChar (ZMod f) ℂ).mulShift (d : ZMod f)) := hg.symm
      _ = ∑ k : ZMod f, Φ₀⁻¹ k * ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k)) := by
            simp only [gaussSum, AddChar.mulShift_apply]
  have h_sum_eq : G * ∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f) =
      ∑ k : ZMod f, Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k)) := by
    rw [Finset.mul_sum]
    simp_rw [h_mul_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  have h_k0 : Φ₀⁻¹ (0 : ZMod f) = 0 := by
    refine MulChar.map_nonunit _ fun hu => ?_
    have hv := congrArg ZMod.val (isUnit_zero_iff.mp hu)
    rw [ZMod.val_zero, ZMod.val_one'' hf.ne'] at hv
    exact Nat.zero_ne_one hv
  have h_term_bd : ∀ k : ZMod f, k ≠ 0 →
      ‖Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖ ≤
        (Real.sin (Real.pi * (k.val : ℝ) / f))⁻¹ := by
    intro k hk
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk (by
      rw [← ZMod.natCast_zmod_val k, h]; simp)
    have hk_lt : k.val < f := ZMod.val_lt k
    have hθ0 : 0 < Real.pi * (k.val : ℝ) / f := by positivity
    have hθπ : Real.pi * (k.val : ℝ) / f < Real.pi := by
      rw [div_lt_iff₀ hf_pos]
      have : (k.val : ℝ) < (f : ℝ) := by exact_mod_cast hk_lt
      nlinarith [Real.pi_pos]
    have h_inner : ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k)) =
        ∑ d ∈ Finset.Icc 1 N, Complex.exp ((2 * (Real.pi * (k.val : ℝ) / f) : ℝ) * Complex.I) ^ d := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hstd := stdAddChar_apply_int_div f k (d : ℤ)
      simp only [Int.cast_natCast] at hstd
      rw [hstd, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [norm_mul, h_inner]
    calc
      ‖Φ₀⁻¹ k‖ * ‖∑ d ∈ Finset.Icc 1 N, Complex.exp ((2 * (Real.pi * (k.val : ℝ) / f) : ℝ) * Complex.I) ^ d‖
          ≤ 1 * (Real.sin (Real.pi * (k.val : ℝ) / f))⁻¹ := by
            gcongr
            · exact (Φ₀⁻¹).norm_le_one k
            · exact norm_geom_Icc_le_inv_sin hθ0 hθπ N
      _ = (Real.sin (Real.pi * (k.val : ℝ) / f))⁻¹ := one_mul _
  have h_sum_bd : ‖G‖ * ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖ ≤
      ∑ m ∈ Finset.Ico 1 f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ := by
    rw [← norm_mul, h_sum_eq]
    calc
      ‖∑ k : ZMod f, Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖
          ≤ ∑ k : ZMod f, ‖Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖ :=
            norm_sum_le _ _
      _ = ∑ k ∈ Finset.univ.filter (fun k : ZMod f => k ≠ 0),
            ‖Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖ := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ZMod f => k ≠ 0)]
            have hzero : ∑ k ∈ Finset.univ.filter (fun k : ZMod f => ¬ k ≠ 0),
                ‖Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖ = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hkeq : k = 0 := not_not.mp (Finset.mem_filter.mp hk).2
              simp [hkeq, h_k0]
            rw [hzero, add_zero]
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : ZMod f => k ≠ 0),
            (Real.sin (Real.pi * (k.val : ℝ) / f))⁻¹ := by
            refine Finset.sum_le_sum fun k hk => h_term_bd k (Finset.mem_filter.mp hk).2
      _ = ∑ m ∈ Finset.Ico 1 f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ := by
            refine Finset.sum_bij (fun k _ => k.val)
              (fun k hk => Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h =>
                (Finset.mem_filter.mp hk).2 (by rw [← ZMod.natCast_zmod_val k, h]; simp), ZMod.val_lt k⟩)
              (fun k₁ _ k₂ _ h => ZMod.val_injective f h)
              (fun m hm => ⟨(m : ZMod f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
                have hmv := congrArg ZMod.val h
                rw [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hm).2, ZMod.val_zero] at hmv
                have := (Finset.mem_Ico.mp hm).1
                omega⟩, ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hm).2⟩)
              (fun _ _ => rfl)
  -- Split `Ico 1 f` into `m ≤ f / 2` and `f / 2 < m`
  have h_sin_bd : ∑ m ∈ Finset.Ico 1 f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ ≤
      (f : ℝ) * (1 + Real.log f) := by
    have hsplit_ico : Finset.Ico 1 f = Finset.Icc 1 (f / 2) ∪ Finset.Ico (f / 2 + 1) f := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj_ico : Disjoint (Finset.Icc 1 (f / 2)) (Finset.Ico (f / 2 + 1) f) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hm1 hm2; omega
    have h_half_le : ∀ m ∈ Finset.Icc 1 (f / 2),
        (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ ≤ (f : ℝ) / 2 * (1 / (m : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m ≤ f / 2 := (Finset.mem_Icc.mp hm).2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hθ0 : 0 ≤ Real.pi * (m : ℝ) / f := by positivity
      have hθπ2 : Real.pi * (m : ℝ) / f ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hf_pos zero_lt_two]
        have h2m : (2 : ℝ) * m ≤ (f : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ f)
        nlinarith [Real.pi_pos]
      have hjord : 2 * (m : ℝ) / f ≤ Real.sin (Real.pi * (m : ℝ) / f) := by
        have h := Real.mul_le_sin hθ0 hθπ2
        calc
          2 * (m : ℝ) / f = 2 / Real.pi * (Real.pi * (m : ℝ) / f) := by
            field_simp [Real.pi_ne_zero]
          _ ≤ Real.sin (Real.pi * (m : ℝ) / f) := h
      rw [inv_le_iff_one_le_mul₀ (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (lt_of_le_of_lt hθπ2 (by linarith [Real.pi_pos])))]
      calc
        1 = (f : ℝ) / 2 * (1 / (m : ℝ)) * (2 * (m : ℝ) / f) := by
          field_simp [hf_pos.ne', hm_pos.ne']
        _ ≤ (f : ℝ) / 2 * (1 / (m : ℝ)) * Real.sin (Real.pi * (m : ℝ) / f) := by
          gcongr
    have h_upper_le : ∑ m ∈ Finset.Ico (f / 2 + 1) f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ ≤
        ∑ m ∈ Finset.Icc 1 (f / 2), (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ := by
      let T : Finset ℕ := (Finset.Ico (f / 2 + 1) f).image (fun m => f - m)
      have h_eq1 : ∑ m ∈ Finset.Ico (f / 2 + 1) f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ =
          ∑ t ∈ T, (Real.sin (Real.pi * (t : ℝ) / f))⁻¹ := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm2 : m < f := (Finset.mem_Ico.mp hm).2
          have harg : Real.pi * ((f - m : ℕ) : ℝ) / f = Real.pi - Real.pi * (m : ℝ) / f := by
            rw [Nat.cast_sub hm2.le]
            field_simp [hf_pos.ne']
          rw [harg, Real.sin_pi_sub]
        · intro m₁ hm₁ m₂ hm₂ h
          dsimp only at h
          have h1 := Finset.mem_Ico.mp hm₁
          have h2 := Finset.mem_Ico.mp hm₂
          omega
      have hsub : T ⊆ Finset.Icc 1 (f / 2) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
        have hm' := Finset.mem_Ico.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [h_eq1]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m ≤ f / 2 := (Finset.mem_Icc.mp hm).2
      have hθ0 : 0 < Real.pi * (m : ℝ) / f := by positivity
      have hθπ : Real.pi * (m : ℝ) / f < Real.pi := by
        rw [div_lt_iff₀ hf_pos]
        have : (m : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : m < f)
        nlinarith [Real.pi_pos]
      exact inv_nonneg.mpr (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).le
    rw [hsplit_ico, Finset.sum_union hdisj_ico]
    calc
      (∑ m ∈ Finset.Icc 1 (f / 2), (Real.sin (Real.pi * (m : ℝ) / f))⁻¹) +
          (∑ m ∈ Finset.Ico (f / 2 + 1) f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹)
          ≤ 2 * ∑ m ∈ Finset.Icc 1 (f / 2), (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ := by linarith
      _ ≤ 2 * ∑ m ∈ Finset.Icc 1 (f / 2), ((f : ℝ) / 2 * (1 / (m : ℝ))) := by
            gcongr with m hm
            exact h_half_le m hm
      _ = (f : ℝ) * ∑ m ∈ Finset.Icc 1 (f / 2), (1 / (m : ℝ)) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ (f : ℝ) * (1 + Real.log f) := by
            gcongr
            by_cases hf2 : f / 2 = 0
            · exfalso; omega
            · calc
                ∑ m ∈ Finset.Icc 1 (f / 2), (1 / (m : ℝ)) ≤ 1 + Real.log (f / 2 : ℕ) :=
                  harmonic_sum_le_one_add_log (f / 2) (Nat.pos_of_ne_zero hf2)
                _ ≤ 1 + Real.log f := by
                    have hlog : Real.log ((f / 2 : ℕ) : ℝ) ≤ Real.log (f : ℝ) :=
                      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hf2)
                        (by exact_mod_cast Nat.div_le_self f 2)
                    linarith
  calc
    ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖
        = (‖G‖ * ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖) / ‖G‖ := by
          rw [mul_div_cancel_left₀ _ hG_pos.ne']
    _ ≤ ((f : ℝ) * (1 + Real.log f)) / Real.sqrt f := by
          have h_bd : Real.sqrt f * ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖ ≤
              (f : ℝ) * (1 + Real.log f) := by
            rw [← hG_norm]; exact h_sum_bd.trans h_sin_bd
          rw [hG_norm]
          exact div_le_div_of_nonneg_right h_bd (Real.sqrt_nonneg f)
    _ = Real.sqrt f * (1 + Real.log f) := by
          have hsqf : 0 < Real.sqrt f := Real.sqrt_pos.mpr hf_pos
          rw [div_eq_mul_inv, mul_assoc, mul_comm (1 + Real.log f), ← mul_assoc]
          congr 1
          calc
            (f : ℝ) * (Real.sqrt f)⁻¹ = (Real.sqrt f * Real.sqrt f) * (Real.sqrt f)⁻¹ := by
              rw [Real.mul_self_sqrt hf_pos.le]
            _ = Real.sqrt f := by rw [mul_assoc, mul_inv_cancel₀ hsqf.ne', mul_one]

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
      obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff fun x => x).mp hdvd
      change p ∣ q at hpq
      have hq : q.Prime := hS' q hqS
      rw [Nat.prime_dvd_prime_iff_eq hp hq] at hpq
      exact hpS (hpq ▸ hqS)
    exact Nat.squarefree_mul hcop |>.mpr ⟨hp.squarefree, ih hS'⟩

theorem polya_vinogradov_nonprincipal {M : ℕ} [NeZero M]
    {Φ : DirichletCharacter ℂ M} (hΦ : Φ ≠ 1) (N : ℕ) :
    ‖∑ d ∈ Finset.Icc 1 N, Φ (d : ZMod M)‖ ≤ 2 * Real.sqrt M * (1 + Real.log M) := by
  let f : ℕ := Φ.conductor
  have hf_dvd : f ∣ M := Φ.conductor_dvd_level
  have hf_ne0 : f ≠ 0 := Φ.conductor_ne_zero
  have hf_pos : 0 < f := Nat.pos_of_ne_zero hf_ne0
  have : NeZero f := ⟨hf_ne0⟩
  have hf1 : 1 < f := by
    by_contra! hle
    have hf_eq1 : f = 1 := by omega
    exact hΦ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := Φ)).mpr hf_eq1)
  let Φ₀ : DirichletCharacter ℂ f := Φ.primitiveCharacter
  have hΦ₀ : Φ₀.IsPrimitive := Φ.primitiveCharacter_isPrimitive
  let S : Finset ℕ := M.primeFactors.filter (fun p => ¬ p ∣ f)
  let R' : ℕ := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hR'_pos : 0 < R' := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  have hR'_sf : Squarefree R' := squarefree_prod_primes S hS_prime
  have hcop_Rf : Nat.Coprime R' f := by
    refine Nat.coprime_of_dvd fun p hp hpR hpf => ?_
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff fun x => x).mp hpR
    change p ∣ q at hpq
    rw [Nat.prime_dvd_prime_iff_eq hp (hS_prime q hqS)] at hpq
    rw [← hpq] at hqS
    exact (Finset.mem_filter.mp hqS).2 hpf
  have hR'_dvd_M : R' ∣ M := by
    have hM0 : M ≠ 0 := NeZero.ne M
    refine (Nat.factorization_le_iff_dvd hR'_pos.ne' hM0).mp fun p => ?_
    by_cases hpS : p ∈ S
    · have hp := hS_prime p hpS
      have hfacR_le : R'.factorization p ≤ 1 := by
        by_contra! hgt
        have hdvd2 : p * p ∣ R' := by
          rw [← sq]
          exact hp.pow_dvd_iff_le_factorization hR'_pos.ne' |>.mpr hgt
        exact hp.ne_one (Nat.isUnit_iff.mp (hR'_sf p hdvd2))
      have hfacR : R'.factorization p = 1 := hfacR_le.antisymm
        (hp.dvd_iff_one_le_factorization hR'_pos.ne' |>.mp (Finset.dvd_prod_of_mem _ hpS))
      have hfacM : 1 ≤ M.factorization p :=
        hp.dvd_iff_one_le_factorization hM0 |>.mp
          (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpS).1)
      omega
    · by_cases hp : p.Prime
      · have hndvd : ¬ p ∣ R' := by
          intro hd
          obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff fun x => x).mp hd
          change p ∣ q at hpq
          rw [Nat.prime_dvd_prime_iff_eq hp (hS_prime q hqS)] at hpq
          exact hpS (hpq ▸ hqS)
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime R' hp]
        exact Nat.zero_le _
  have hRf_dvd_M : R' * f ∣ M := hcop_Rf.mul_dvd_of_dvd_of_dvd hR'_dvd_M hf_dvd
  have hRf_le_M : (R' : ℝ) * (f : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hRf_dvd_M
  have hcop_iff : ∀ d : ℕ, Nat.Coprime d M ↔ Nat.Coprime d f ∧ Nat.Coprime d R' := by
    intro d
    constructor
    · intro h
      exact ⟨h.coprime_dvd_right hf_dvd, h.coprime_dvd_right hR'_dvd_M⟩
    · rintro ⟨hdf, hdR⟩
      refine Nat.coprime_of_dvd fun p hp hpd hpM => ?_
      by_cases hpf : p ∣ f
      · exact hp.ne_one (Nat.eq_one_of_dvd_one (hdf ▸ Nat.dvd_gcd hpd hpf))
      · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpM, NeZero.ne M⟩, hpf⟩
        exact hp.ne_one (Nat.eq_one_of_dvd_one (hdR ▸ Nat.dvd_gcd hpd (Finset.dvd_prod_of_mem _ hpS)))
  have hΦ_eq : ∀ d : ℕ,
      Φ (d : ZMod M) = Φ₀ (d : ZMod f) * if Nat.Coprime d R' then 1 else 0 := by
    intro d
    split_ifs with hdR
    · rw [mul_one]
      by_cases hdf : Nat.Coprime d f
      · have hdM : Nat.Coprime d M := (hcop_iff d).mpr ⟨hdf, hdR⟩
        have hcop_z : IsCoprime (d : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hdM
        have h := Φ.primitiveCharacter_apply_of_isCoprime hcop_z
        simpa [Φ₀] using h.symm
      · have hdM : ¬ Nat.Coprime d M := fun h => hdf ((hcop_iff d).mp h).1
        have hnuM : ¬ IsUnit (d : ZMod M) := by
          rw [ZMod.isUnit_iff_coprime]; exact hdM
        have hnuf : ¬ IsUnit (d : ZMod f) := by
          rw [ZMod.isUnit_iff_coprime]; exact hdf
        rw [MulChar.map_nonunit _ hnuM, MulChar.map_nonunit _ hnuf]
    · rw [mul_zero]
      have hdM : ¬ Nat.Coprime d M := fun h => hdR ((hcop_iff d).mp h).2
      have hnuM : ¬ IsUnit (d : ZMod M) := by
        rw [ZMod.isUnit_iff_coprime]; exact hdM
      exact MulChar.map_nonunit _ hnuM
  have hmoeb_ind : ∀ d : ℕ, 1 ≤ d →
      (if Nat.Coprime d R' then (1 : ℂ) else 0) =
        ∑ g ∈ R'.divisors, if g ∣ d then (ArithmeticFunction.moebius g : ℂ) else 0 := by
    intro d hd1
    have hgcd_pos : 0 < Nat.gcd d R' := Nat.gcd_pos_of_pos_right d hR'_pos
    have hz : ∑ g ∈ (Nat.gcd d R').divisors, (ArithmeticFunction.moebius g : ℤ) =
        if Nat.gcd d R' = 1 then 1 else 0 := by
      have hz_app := congrArg (fun F : ArithmeticFunction ℤ => F (Nat.gcd d R'))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hz_app
      exact hz_app
    have hzc : (if Nat.Coprime d R' then (1 : ℂ) else 0) =
        ∑ g ∈ (Nat.gcd d R').divisors, (ArithmeticFunction.moebius g : ℂ) := by
      have hzc0 := congrArg (Int.cast : ℤ → ℂ) hz
      push_cast at hzc0
      simpa [Nat.Coprime] using hzc0.symm
    rw [hzc, ← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext g
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, hgcd_pos.ne', hR'_pos.ne',
        ne_eq, not_false_eq_true]
      constructor
      · rintro ⟨⟨hg1, hg2⟩, _⟩; exact ⟨⟨hg2, trivial⟩, hg1⟩
      · rintro ⟨⟨hg2, _⟩, hg1⟩; exact ⟨⟨hg1, hg2⟩, trivial⟩) (fun _ _ => rfl)
  have h_rearrange : ∑ d ∈ Finset.Icc 1 N, Φ (d : ZMod M) =
      ∑ g ∈ R'.divisors, (ArithmeticFunction.moebius g : ℂ) * Φ₀ (g : ZMod f) *
        ∑ t ∈ Finset.Icc 1 (N / g), Φ₀ (t : ZMod f) := by
    have hstep1 : ∑ d ∈ Finset.Icc 1 N, Φ (d : ZMod M) =
        ∑ d ∈ Finset.Icc 1 N, ∑ g ∈ R'.divisors,
          if g ∣ d then (ArithmeticFunction.moebius g : ℂ) * Φ₀ (d : ZMod f) else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hΦ_eq d, hmoeb_ind d (Finset.mem_Icc.mp hd).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d / g)
      (fun d hd => by
        have hd_mem := (Finset.mem_filter.mp hd).1
        have hgd : g ∣ d := (Finset.mem_filter.mp hd).2
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem).1
        have hdN : d ≤ N := (Finset.mem_Icc.mp hd_mem).2
        refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hdN⟩
        exact Nat.div_pos (Nat.le_of_dvd hd1 hgd) hg0)
      (fun d₁ hd₁ d₂ hd₂ heq => by
        have h1 := (Finset.mem_filter.mp hd₁).2
        have h2 := (Finset.mem_filter.mp hd₂).2
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq])
      (fun t ht => ⟨g * t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hg0 (Finset.mem_Icc.mp ht).1,
          (Nat.mul_le_mul_left g (Finset.mem_Icc.mp ht).2).trans (Nat.mul_div_le N g)⟩,
        dvd_mul_right g t⟩, Nat.mul_div_cancel_left t hg0⟩)
      (fun d hd => by
        have hgd : g ∣ d := (Finset.mem_filter.mp hd).2
        have hmul : (d : ZMod f) = (g : ZMod f) * ((d / g : ℕ) : ZMod f) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hgd]
          push_cast; rfl
        rw [hmul, map_mul]
        ring)
  rw [h_rearrange]
  have hlog : 1 + Real.log f ≤ 1 + Real.log M := by
    gcongr
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hf_dvd
  calc
    ‖∑ g ∈ R'.divisors, (ArithmeticFunction.moebius g : ℂ) * Φ₀ (g : ZMod f) *
        ∑ t ∈ Finset.Icc 1 (N / g), Φ₀ (t : ZMod f)‖
        ≤ ∑ g ∈ R'.divisors, ‖(ArithmeticFunction.moebius g : ℂ) * Φ₀ (g : ZMod f) *
            ∑ t ∈ Finset.Icc 1 (N / g), Φ₀ (t : ZMod f)‖ := norm_sum_le _ _
    _ ≤ ∑ _g ∈ R'.divisors, (Real.sqrt f * (1 + Real.log f)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_intCast]
          have hm : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := g)
          have h1 : |(ArithmeticFunction.moebius g : ℝ)| * ‖Φ₀ (g : ZMod f)‖ ≤ 1 := by
            calc
              |(ArithmeticFunction.moebius g : ℝ)| * ‖Φ₀ (g : ZMod f)‖ ≤ 1 * 1 :=
                mul_le_mul hm (Φ₀.norm_le_one _) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc
            |(ArithmeticFunction.moebius g : ℝ)| * ‖Φ₀ (g : ZMod f)‖ *
                ‖∑ t ∈ Finset.Icc 1 (N / g), Φ₀ (t : ZMod f)‖
                ≤ 1 * (Real.sqrt f * (1 + Real.log f)) := by
                  exact mul_le_mul h1 (polya_vinogradov_primitive hf1 hΦ₀ (N / g))
                    (norm_nonneg _) zero_le_one
            _ = Real.sqrt f * (1 + Real.log f) := one_mul _
    _ = (R'.divisors.card : ℝ) * (Real.sqrt f * (1 + Real.log f)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.sqrt R') * (Real.sqrt f * (1 + Real.log M)) := by
          gcongr
          exact card_divisors_le_two_sqrt_of_squarefree hR'_pos hR'_sf
    _ = 2 * (Real.sqrt R' * Real.sqrt f) * (1 + Real.log M) := by ring
    _ ≤ 2 * Real.sqrt M * (1 + Real.log M) := by
          have hlogM_nn : 0 ≤ 1 + Real.log M :=
            add_nonneg zero_le_one (Real.log_nonneg (by
              have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
              exact_mod_cast hM1))
          have hsq_le : Real.sqrt R' * Real.sqrt f ≤ Real.sqrt M := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg R')]
            exact Real.sqrt_le_sqrt hRf_le_M
          gcongr

/-! ### Section B: Jacobi Character, Mod-8 Orthogonality, and Off-Diagonal Bound -/

def oddPart (n : ℕ) : ℕ := n / 2 ^ (n.factorization 2)

lemma oddPart_odd {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) :=
  Nat.odd_iff.mpr (by
    have hndvd : ¬ 2 ∣ oddPart n := Nat.not_dvd_ordCompl Nat.prime_two hn
    omega)

lemma oddPart_mul (m n : ℕ) : oddPart (m * n) = oddPart m * oddPart n :=
  Nat.ordCompl_mul m n 2

lemma oddPart_dvd (n : ℕ) : oddPart n ∣ n :=
  Nat.ordCompl_dvd n 2

lemma oddPart_le (n : ℕ) : oddPart n ≤ n :=
  Nat.ordCompl_le n 2

lemma two_pow_mul_oddPart (n : ℕ) : 2 ^ (n.factorization 2) * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

def jacobiDirichletChar (k : ℕ) [NeZero k] : DirichletCharacter ℂ k where
  toFun a := (jacobiSym (a.val : ℤ) k : ℂ)
  map_one' := by
    by_cases hk : k = 1
    · subst hk; simp [jacobiSym]
    · have hk1 : 1 < k := by have := Nat.pos_of_ne_zero (NeZero.ne k); omega
      rw [ZMod.val_one'' hk1.ne', Nat.cast_one, jacobiSym.one_left]
      simp
  map_mul' a b := by
    have hz : ((a * b).val : ℤ) % (k : ℤ) = ((a.val : ℤ) * (b.val : ℤ)) % (k : ℤ) := by
      rw [ZMod.val_mul]
      push_cast
      rw [Int.emod_emod]
    rw [← Int.cast_mul, ← jacobiSym.mul_left, jacobiSym.mod_left (a.val * b.val : ℤ) k,
      ← hz, ← jacobiSym.mod_left]
  map_nonunit' a ha := by
    have hnc : ¬ Nat.Coprime a.val k := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact ha
    have hg : ((a.val : ℤ)).gcd (k : ℤ) ≠ 1 := by
      intro h1
      apply hnc
      exact h1
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr hg, Int.cast_zero]

lemma jacobiDirichletChar_natCast (k d : ℕ) [NeZero k] :
    jacobiDirichletChar k (d : ZMod k) = (jacobiSym (d : ℤ) k : ℂ) := by
  change (jacobiSym ((d : ZMod k).val : ℤ) k : ℂ) = (jacobiSym (d : ℤ) k : ℂ)
  rw [jacobiSym.mod_left ((d : ZMod k).val : ℤ) k, jacobiSym.mod_left (d : ℤ) k]
  congr 1
  rw [ZMod.val_natCast, Int.natCast_emod, Int.emod_emod]

private def mod8Char1 : DirichletCharacter ℂ 8 where
  toFun a := (ZMod.χ₄ (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) a) : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [map_mul]
  map_nonunit' a ha := by
    have h4 : ¬ IsUnit (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) a) := by
      intro hu
      apply ha
      rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
      have hu_cop : a.val.Coprime 4 := by
        rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.isUnit_iff_coprime] at hu
        exact hu
      have h8 : a.val.Coprime (2 ^ 3) := (hu_cop.coprime_dvd_right (by norm_num : 2 ∣ 4)).pow_right 3
      simpa using h8
    rw [MulChar.map_nonunit _ h4, Int.cast_zero]

def mod8Char : Fin 4 → DirichletCharacter ℂ 8
  | 0 => 1
  | 1 => mod8Char1
  | 2 => ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)
  | 3 => ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)

lemma mod8_indicator_eq {r : ℕ} (hr : r ∈ ({1, 3, 5, 7} : Finset ℕ)) (d : ℕ) :
    (if d % 8 = r then (1 : ℂ) else 0) =
      (1 / 4 : ℂ) * ∑ i : Fin 4, star (mod8Char i (r : ZMod 8)) * mod8Char i (d : ZMod 8) := by
  have hr_eq : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hr
  have hd8 : (d : ZMod 8) = ((d % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_mod]
  have hsum4 : ∀ m : ℕ, m < 8 →
      ((if m = r then (1 : ℂ) else 0) =
        (1 / 4 : ℂ) * (star (mod8Char 0 (r : ZMod 8)) * mod8Char 0 (m : ZMod 8) +
          star (mod8Char 1 (r : ZMod 8)) * mod8Char 1 (m : ZMod 8) +
          star (mod8Char 2 (r : ZMod 8)) * mod8Char 2 (m : ZMod 8) +
          star (mod8Char 3 (r : ZMod 8)) * mod8Char 3 (m : ZMod 8))) := by
    intro m hm
    have h_even_or : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    have hmod8_1 : ∀ x : ℕ, mod8Char 1 (x : ZMod 8) = (ZMod.χ₄ (x : ZMod 4) : ℂ) := fun x => by
      change (ZMod.χ₄ (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) (x : ZMod 8)) : ℂ) = _
      rw [map_natCast]
    have hmod8_2 : ∀ x : ℕ, mod8Char 2 (x : ZMod 8) = (ZMod.χ₈ (x : ZMod 8) : ℂ) := fun x => rfl
    have hmod8_3 : ∀ x : ℕ, mod8Char 3 (x : ZMod 8) = (ZMod.χ₈' (x : ZMod 8) : ℂ) := fun x => rfl
    have hmod8_0 : ∀ x : ℕ, mod8Char 0 (x : ZMod 8) = if Nat.Coprime x 8 then 1 else 0 := fun x => by
      simp only [mod8Char]
      by_cases hx : Nat.Coprime x 8
      · have hu : IsUnit (x : ZMod 8) := (ZMod.isUnit_iff_coprime x 8).mpr hx
        rw [MulChar.one_apply hu]
        simp [hx]
      · have hnu : ¬ IsUnit (x : ZMod 8) := by rwa [ZMod.isUnit_iff_coprime]
        rw [MulChar.map_nonunit _ hnu]
        simp [hx]
    simp only [hmod8_0, hmod8_1, hmod8_2, hmod8_3, ZMod.χ₄_nat_eq_if_mod_four,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈'_nat_eq_if_mod_eight]
    rcases hr_eq with rfl | rfl | rfl | rfl <;>
      rcases h_even_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Nat.Coprime]
  rw [Fin.sum_univ_four, hd8]
  simpa only [add_assoc] using hsum4 (d % 8) (Nat.mod_lt d (by norm_num))

private lemma exists_prime_odd_factorization_of_not_isSquare {k : ℕ} (hk0 : k ≠ 0) (hnsq : ¬ IsSquare k) :
    ∃ p ∈ k.primeFactors, Odd (k.factorization p) := by
  by_contra! hall
  have heven : ∀ p ∈ k.primeFactors, Even (k.factorization p) := fun p hp =>
    Nat.not_odd_iff_even.mp (hall p hp)
  let s : ℕ := ∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2)
  have hs2 : s * s = k := by
    calc
      s * s = ∏ p ∈ k.primeFactors, (p ^ (k.factorization p / 2) * p ^ (k.factorization p / 2)) := by
            simp only [s, Finset.prod_mul_distrib]
      _ = ∏ p ∈ k.primeFactors, p ^ (k.factorization p) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [← pow_add]
            have he := even_iff_two_dvd.mp (heven p hp)
            have hsum : k.factorization p / 2 + k.factorization p / 2 = k.factorization p := by omega
            rw [hsum]
      _ = k := Nat.prod_factorization_pow_eq_self hk0
  exact hnsq ⟨s, hs2.symm⟩

lemma jacobi_twist_ne_one_of_not_isSquare {k : ℕ} [NeZero k] (hk : Odd k) (hnsq : ¬ IsSquare k)
    (η : DirichletCharacter ℂ 8) :
    η.changeLevel (dvd_mul_right 8 k) * (jacobiDirichletChar k).changeLevel (dvd_mul_left k 8) ≠ 1 := by
  have hk0 : k ≠ 0 := NeZero.ne k
  obtain ⟨p, hp_mem, hp_odd⟩ := exists_prime_odd_factorization_of_not_isSquare hk0 hnsq
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    subst hp2
    have h2dvd : 2 ∣ k := Nat.dvd_of_mem_primeFactors hp_mem
    have := Nat.odd_iff.mp hk
    omega
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp_ne2
  obtain ⟨a, ha_nsq⟩ := FiniteField.exists_nonsquare hrc
  let a₀ : ℕ := a.val
  have ha₀_eq : (a₀ : ZMod p) = a := ZMod.natCast_zmod_val a
  have hleg : legendreSym p (a₀ : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    simpa [ha₀_eq] using ha_nsq
  have hpa₀ : ¬ p ∣ a₀ := by
    intro hdvd
    have ha0 : a = 0 := by
      rw [← ha₀_eq, ZMod.natCast_eq_zero_iff]
      exact hdvd
    exact ha_nsq (ha0 ▸ ⟨0, by simp⟩)
  let e : ℕ := k.factorization p
  let k' : ℕ := k / p ^ e
  have hk_decomp : p ^ e * k' = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hk'_ne : k' ≠ 0 := (Nat.ordCompl_pos p hk0).ne'
  have hcop_pk' : Nat.Coprime p k' := Nat.coprime_ordCompl hp hk0
  have hcop_p8 : Nat.Coprime p 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact (hp.coprime_iff_not_dvd.mpr fun h => hp_ne2 (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp h)).pow_right 3
  have hcop_cr : Nat.Coprime (8 * k') (p ^ e) :=
    ((hcop_p8.symm.mul_left hcop_pk'.symm).pow_right e)
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hcop_cr 1 a₀
  have hu_mod8 : (u : ZMod 8) = 1 := by
    have h := hu1.of_dvd (dvd_mul_right 8 k')
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact h
  have hu_modk' : (u : ZMod k') = 1 := by
    have h := hu1.of_dvd (dvd_mul_left k' 8)
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact h
  have hu_modp : (u : ZMod p) = (a₀ : ZMod p) := by
    have he1 : 1 ≤ e := hp.dvd_iff_one_le_factorization hk0 |>.mp (Nat.dvd_of_mem_primeFactors hp_mem)
    have h := hu2.of_dvd (dvd_pow_self p (by omega))
    exact (ZMod.natCast_eq_natCast_iff u a₀ p).mpr h
  have hcop_uk : Nat.Coprime u k := by
    rw [← hk_decomp]
    refine Nat.Coprime.mul_right ?_ ?_
    · refine Nat.Coprime.pow_right e ?_
      refine (hp.coprime_iff_not_dvd.mpr fun hpu => hpa₀ ?_).symm
      have h0 : (u : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff u p).mpr hpu
      rw [hu_modp] at h0
      exact (ZMod.natCast_eq_zero_iff a₀ p).mp h0
    · rw [← ZMod.isUnit_iff_coprime, hu_modk']
      exact isUnit_one
  have hcop_u8 : Nat.Coprime u 8 := by
    rw [← ZMod.isUnit_iff_coprime, hu_mod8]
    exact isUnit_one
  have hcop_u8k : Nat.Coprime u (8 * k) := hcop_u8.mul_right hcop_uk
  have h_isCop : IsCoprime (u : ℤ) ((8 * k : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_u8k
  have hval : (η.changeLevel (dvd_mul_right 8 k) * (jacobiDirichletChar k).changeLevel (dvd_mul_left k 8))
      ((u : ℕ) : ZMod (8 * k)) = -1 := by
    rw [show ((u : ℕ) : ZMod (8 * k)) = ((u : ℤ) : ZMod (8 * k)) by push_cast; rfl,
      MulChar.mul_apply,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ h_isCop,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ h_isCop]
    push_cast
    rw [hu_mod8, map_one, one_mul, jacobiDirichletChar_natCast]
    have hJk' : jacobiSym (u : ℤ) k' = 1 := by
      have : NeZero k' := ⟨hk'_ne⟩
      have hu1_k' : u % k' = 1 % k' := hu1.of_dvd (dvd_mul_left k' 8)
      rw [jacobiSym.mod_left (u : ℤ) k', ← Int.natCast_emod, hu1_k', Int.natCast_emod,
        Nat.cast_one, ← jacobiSym.mod_left (1 : ℤ) k', jacobiSym.one_left]
    have hJpe : jacobiSym (u : ℤ) (p ^ e) = -1 := by
      rw [jacobiSym.pow_right, ← jacobiSym.legendreSym.to_jacobiSym]
      have hmodp : legendreSym p (u : ℤ) = legendreSym p (a₀ : ℤ) := by
        rw [legendreSym.mod p (u : ℤ), legendreSym.mod p (a₀ : ℤ)]
        have he1 : 1 ≤ e := hp.dvd_iff_one_le_factorization hk0 |>.mp (Nat.dvd_of_mem_primeFactors hp_mem)
        have hcong : u % p = a₀ % p := hu2.of_dvd (dvd_pow_self p (by omega))
        rw [← Int.natCast_emod, ← Int.natCast_emod, hcong]
      rw [hmodp, hleg]
      exact hp_odd.neg_one_pow
    rw [← hk_decomp, jacobiSym.mul_right' (u : ℤ) (pow_ne_zero e hp.ne_zero) hk'_ne,
      hJpe, hJk', mul_one, Int.cast_neg, Int.cast_one]
  intro h1
  rw [h1] at hval
  have h_one : (1 : DirichletCharacter ℂ (8 * k)) (u : ZMod (8 * k)) = 1 := by
    have hu_unit : IsUnit (u : ZMod (8 * k)) := (ZMod.isUnit_iff_coprime u (8 * k)).mpr hcop_u8k
    exact MulChar.one_apply hu_unit
  rw [h_one] at hval
  norm_num at hval

theorem jacobi_sum_mod_eight_bound (m n X : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {r : ℕ} (hr : r ∈ ({1, 3, 5, 7} : Finset ℕ)) (hnsq : ¬ IsSquare (oddPart (m * n))) :
    ‖∑ d ∈ (Finset.Icc 1 X).filter (fun d => d % 8 = r),
        ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖ ≤
      32 * Real.sqrt (m * n) * (1 + Real.log (m * n)) := by
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  let k : ℕ := oddPart (m * n)
  let e : ℕ := (m * n).factorization 2
  have hk_odd : Odd k := oddPart_odd hmn_pos.ne'
  have hk_ne : k ≠ 0 := hk_odd.pos.ne'
  have : NeZero k := ⟨hk_ne⟩
  have hmn_eq : 2 ^ e * k = m * n := two_pow_mul_oddPart (m * n)
  have hr_eq : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hr
  have hr_odd : Odd r := by rcases hr_eq with rfl | rfl | rfl | rfl <;> decide
  let ε : ℤ := (ZMod.χ₈ r) ^ e * if k % 4 = 3 ∧ r % 4 = 3 then -1 else 1
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by
    have hχ8 : ZMod.χ₈ r = 1 ∨ ZMod.χ₈ r = -1 := by
      rcases hr_eq with rfl | rfl | rfl | rfl <;> decide
    have h1 : (ZMod.χ₈ r) ^ e = 1 ∨ (ZMod.χ₈ r) ^ e = -1 := by
      rcases hχ8 with h | h
      · left; rw [h, one_pow]
      · rw [h]; exact neg_one_pow_eq_or ℤ e
    have h2 : (if k % 4 = 3 ∧ r % 4 = 3 then (-1 : ℤ) else 1) = 1 ∨
        (if k % 4 = 3 ∧ r % 4 = 3 then (-1 : ℤ) else 1) = -1 := by
      split_ifs <;> simp
    have hε : ε = 1 ∨ ε = -1 := by
      dsimp only [ε]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · left; rw [h1, h2]; norm_num
      · right; rw [h1, h2]; norm_num
      · right; rw [h1, h2]; norm_num
      · left; rw [h1, h2]; norm_num
    rcases hε with h | h <;> simp [h]
  have hterm_eq : ∀ d : ℕ, d % 8 = r →
      ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ) =
        (ε : ℂ) * jacobiDirichletChar k (d : ZMod k) := by
    intro d hd8
    have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
    have hmul_sym : jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d = jacobiSym ((m * n : ℕ) : ℤ) d := by
      rw [← jacobiSym.mul_left, Int.natCast_mul]
    rw [hmul_sym, ← hmn_eq, Int.natCast_mul, jacobiSym.mul_left, Int.natCast_pow, jacobiSym.pow_left,
      show ((2 : ℕ) : ℤ) = (2 : ℤ) from rfl,
      jacobiSym.at_two hd_odd, ZMod.χ₈_nat_mod_eight d, hd8]
    have hrec : jacobiSym (k : ℤ) d =
        (if k % 4 = 3 ∧ r % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (d : ℤ) k := by
      have hd4 : d % 4 = r % 4 := by omega
      by_cases hk4 : k % 4 = 3 <;> by_cases hr4 : r % 4 = 3
      · simp only [hk4, hr4, and_self, ↓reduceIte]
        rw [jacobiSym.quadratic_reciprocity_three_mod_four hk4 (hd4 ▸ hr4)]
        ring
      · simp only [hk4, hr4, and_false, ↓reduceIte, one_mul]
        have h_or : k % 4 = 1 ∨ r % 4 = 1 := by
          have hk2 := Nat.odd_iff.mp hk_odd
          have hr2 := Nat.odd_iff.mp hr_odd
          omega
        rcases h_or with hk1 | hr1
        · exact jacobiSym.quadratic_reciprocity_one_mod_four hk1 hd_odd
        · exact jacobiSym.quadratic_reciprocity_one_mod_four' hk_odd (hd4 ▸ hr1)
      · simp only [hk4, hr4, false_and, ↓reduceIte, one_mul]
        have hk1 : k % 4 = 1 := by have := Nat.odd_iff.mp hk_odd; omega
        exact jacobiSym.quadratic_reciprocity_one_mod_four hk1 hd_odd
      · simp only [hk4, hr4, false_and, ↓reduceIte, one_mul]
        have hk1 : k % 4 = 1 := by have := Nat.odd_iff.mp hk_odd; omega
        exact jacobiSym.quadratic_reciprocity_one_mod_four hk1 hd_odd
    rw [hrec]
    push_cast [ε, jacobiDirichletChar_natCast]
    ring
  have hsum_eq :
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d % 8 = r),
        ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ) =
      (ε : ℂ) * (1 / 4 : ℂ) * ∑ i : Fin 4, star (mod8Char i (r : ZMod 8)) *
        ∑ d ∈ Finset.Icc 1 X,
          ((mod8Char i).changeLevel (dvd_mul_right 8 k) *
            (jacobiDirichletChar k).changeLevel (dvd_mul_left k 8)) (d : ZMod (8 * k)) := by
    have h1 :
        ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d % 8 = r),
          ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ) =
        (ε : ℂ) * ∑ d ∈ Finset.Icc 1 X,
          (if d % 8 = r then (1 : ℂ) else 0) * jacobiDirichletChar k (d : ZMod k) := by
      have hite : ∑ d ∈ Finset.Icc 1 X,
          (if d % 8 = r then (1 : ℂ) else 0) * jacobiDirichletChar k (d : ZMod k) =
          ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d % 8 = r), jacobiDirichletChar k (d : ZMod k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
      rw [hite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      exact hterm_eq d (Finset.mem_filter.mp hd).2
    rw [h1]
    have h2 :
        ∑ d ∈ Finset.Icc 1 X,
          (if d % 8 = r then (1 : ℂ) else 0) * jacobiDirichletChar k (d : ZMod k) =
        (1 / 4 : ℂ) * ∑ i : Fin 4, star (mod8Char i (r : ZMod 8)) *
          ∑ d ∈ Finset.Icc 1 X,
            ((mod8Char i).changeLevel (dvd_mul_right 8 k) *
              (jacobiDirichletChar k).changeLevel (dvd_mul_left k 8)) (d : ZMod (8 * k)) := by
      have hterm : ∀ d : ℕ,
          (if d % 8 = r then (1 : ℂ) else 0) * jacobiDirichletChar k (d : ZMod k) =
          ∑ i : Fin 4, (1 / 4 : ℂ) * (star (mod8Char i (r : ZMod 8)) *
            ((mod8Char i).changeLevel (dvd_mul_right 8 k) *
              (jacobiDirichletChar k).changeLevel (dvd_mul_left k 8)) (d : ZMod (8 * k))) := by
        intro d
        rw [mod8_indicator_eq hr d, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul_char :
            ((mod8Char i).changeLevel (dvd_mul_right 8 k) *
              (jacobiDirichletChar k).changeLevel (dvd_mul_left k 8)) (d : ZMod (8 * k)) =
            mod8Char i (d : ZMod 8) * jacobiDirichletChar k (d : ZMod k) := by
          by_cases hd8k : Nat.Coprime d (8 * k)
          · have hcop_z : IsCoprime (d : ℤ) ((8 * k : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hd8k
            rw [MulChar.mul_apply,
              show (d : ZMod (8 * k)) = ((d : ℤ) : ZMod (8 * k)) by push_cast; rfl,
              DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop_z,
              DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop_z]
            push_cast; rfl
          · have hnu : ¬ IsUnit (d : ZMod (8 * k)) := by rwa [ZMod.isUnit_iff_coprime]
            rw [MulChar.map_nonunit _ hnu]
            by_cases hd8 : Nat.Coprime d 8
            · have hdk : ¬ Nat.Coprime d k := fun h => hd8k (hd8.mul_right h)
              have hnuk : ¬ IsUnit (d : ZMod k) := by rwa [ZMod.isUnit_iff_coprime]
              rw [MulChar.map_nonunit _ hnuk, mul_zero]
            · have hnu8 : ¬ IsUnit (d : ZMod 8) := by rwa [ZMod.isUnit_iff_coprime]
              rw [MulChar.map_nonunit _ hnu8, zero_mul]
        rw [hmul_char]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [h2]
    ring
  rw [hsum_eq, norm_mul, norm_mul, hε_norm, one_mul]
  have h14 : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
    norm_num
  rw [h14]
  have hk_le_mn : k ≤ m * n := oddPart_le (m * n)
  have hM_le : ((8 * k : ℕ) : ℝ) ≤ 8 * ((m * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 8 hk_le_mn
  have hsqrt8 : Real.sqrt ((8 * k : ℕ) : ℝ) ≤ 3 * Real.sqrt ((m * n : ℕ) : ℝ) := by
    calc
      Real.sqrt ((8 * k : ℕ) : ℝ) ≤ Real.sqrt (8 * ((m * n : ℕ) : ℝ)) := Real.sqrt_le_sqrt hM_le
      _ = Real.sqrt 8 * Real.sqrt ((m * n : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
      _ ≤ 3 * Real.sqrt ((m * n : ℕ) : ℝ) := by
            gcongr
            rw [Real.sqrt_le_iff]
            norm_num
  have hlog8 : 1 + Real.log ((8 * k : ℕ) : ℝ) ≤ 4 * (1 + Real.log ((m * n : ℕ) : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (m * n : ℕ) := by exact_mod_cast hmn_pos
    have hlog_mn : 0 ≤ Real.log ((m * n : ℕ) : ℝ) := Real.log_nonneg h1
    have hlog8_le : Real.log 8 ≤ 3 := by
      have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
        calc
          (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := by gcongr
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      exact Real.log_le_iff_le_exp (by norm_num) |>.mpr hexp3
    calc
      1 + Real.log ((8 * k : ℕ) : ℝ)
          ≤ 1 + Real.log (8 * ((m * n : ℕ) : ℝ)) := by
            gcongr
      _ = 1 + Real.log 8 + Real.log ((m * n : ℕ) : ℝ) := by
            rw [Real.log_mul (by norm_num) (by positivity)]; ring
      _ ≤ 1 + 3 + Real.log ((m * n : ℕ) : ℝ) := by linarith
      _ ≤ 4 * (1 + Real.log ((m * n : ℕ) : ℝ)) := by linarith
  have hsum_i : ‖∑ i : Fin 4, star (mod8Char i (r : ZMod 8)) *
      ∑ d ∈ Finset.Icc 1 X,
        ((mod8Char i).changeLevel (dvd_mul_right 8 k) *
          (jacobiDirichletChar k).changeLevel (dvd_mul_left k 8)) (d : ZMod (8 * k))‖ ≤
      4 * (2 * Real.sqrt (8 * k : ℕ) * (1 + Real.log (8 * k : ℕ))) := by
    calc
      ‖∑ i : Fin 4, _‖ ≤ ∑ i : Fin 4, ‖star (mod8Char i (r : ZMod 8)) * _‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, (2 * Real.sqrt (8 * k : ℕ) * (1 + Real.log (8 * k : ℕ))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_star]
            have hne := jacobi_twist_ne_one_of_not_isSquare hk_odd hnsq (mod8Char i)
            calc
              ‖mod8Char i (r : ZMod 8)‖ * ‖∑ d ∈ Finset.Icc 1 X, _‖
                  ≤ 1 * (2 * Real.sqrt (8 * k : ℕ) * (1 + Real.log (8 * k : ℕ))) := by
                    gcongr
                    · exact (mod8Char i).norm_le_one _
                    · exact polya_vinogradov_nonprincipal hne X
              _ = 2 * Real.sqrt (8 * k : ℕ) * (1 + Real.log (8 * k : ℕ)) := one_mul _
      _ = 4 * (2 * Real.sqrt (8 * k : ℕ) * (1 + Real.log (8 * k : ℕ))) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  calc
    (1 / 4 : ℝ) * ‖∑ i : Fin 4, _‖
        ≤ (1 / 4 : ℝ) * (4 * (2 * Real.sqrt (8 * k : ℕ) * (1 + Real.log (8 * k : ℕ)))) := by gcongr
    _ = 2 * Real.sqrt (8 * k : ℕ) * (1 + Real.log (8 * k : ℕ)) := by ring
    _ ≤ 2 * (3 * Real.sqrt ((m * n : ℕ) : ℝ)) * (4 * (1 + Real.log ((m * n : ℕ) : ℝ))) := by
          have hk1 : (1 : ℝ) ≤ (8 * k : ℕ) := by exact_mod_cast Nat.mul_pos (by norm_num) hk_odd.pos
          have hlogk : 0 ≤ 1 + Real.log (8 * k : ℕ) := add_nonneg zero_le_one (Real.log_nonneg hk1)
          gcongr
    _ = 24 * Real.sqrt ((m * n : ℕ) : ℝ) * (1 + Real.log ((m * n : ℕ) : ℝ)) := by ring
    _ ≤ 32 * Real.sqrt (m * n) * (1 + Real.log (m * n)) := by
          have h1 : (1 : ℝ) ≤ (m * n : ℕ) := by exact_mod_cast hmn_pos
          have hlogmn : 0 ≤ 1 + Real.log (m * n) := by
            refine add_nonneg zero_le_one ?_
            exact Real.log_nonneg (by push_cast at h1 ⊢; exact h1)
          push_cast
          gcongr
          norm_num

/-! ### Section C: Gaussian Helpers, Diagonal `corePart` Factorization, Mean-Square, and `eq. (108)` -/

private lemma inv_exp_sub_one_le {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) / (1 - Real.exp (-t)) ≤ t⁻¹ := by
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hexp_gt1 : 1 < Real.exp t := by linarith [Real.add_one_le_exp t]
  have h1 : Real.exp (-t) / (1 - Real.exp (-t)) = (Real.exp t - 1)⁻¹ := by
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne', (sub_pos.mpr hexp_gt1).ne']
  rw [h1]
  exact inv_anti₀ ht (by linarith [Real.add_one_le_exp t])

private lemma pow_mul_exp_half_le_one {k : ℕ} (hk : k ≤ 3) {t : ℝ} (_ht : 0 ≤ t) :
    t ^ k * Real.exp (-(Real.pi / 2) * t ^ 2) ≤ 1 := by
  let u : ℝ := Real.pi / 2 * t ^ 2
  have hu_nn : 0 ≤ u := by positivity
  have hexp_ge : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu_nn 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    exact h
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hpow_le : t ^ k ≤ Real.exp u := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · simp; linarith
    · rw [pow_one]
      have h1 : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      have h2 : t ^ 2 ≤ u := by dsimp only [u]; nlinarith [sq_nonneg t]
      linarith [hexp_ge, show 0 ≤ u ^ 2 / 2 by positivity]
    · have h2 : t ^ 2 ≤ u := by dsimp only [u]; nlinarith [sq_nonneg t]
      linarith [hexp_ge, show 0 ≤ u ^ 2 / 2 by positivity]
    · have h3 : t ^ 3 ≤ t ^ 2 / 2 + t ^ 4 / 2 := by nlinarith [sq_nonneg (t * (t - 1))]
      have h2 : t ^ 2 / 2 ≤ u := by dsimp only [u]; nlinarith [sq_nonneg t]
      have h4 : t ^ 4 / 2 ≤ u ^ 2 / 2 := by
        have hpi4 : (1 : ℝ) ≤ (Real.pi / 2) ^ 2 := by nlinarith
        dsimp only [u]
        nlinarith [sq_nonneg (t ^ 2)]
      linarith
  rw [show -(Real.pi / 2) * t ^ 2 = -u by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ hpow_le (Real.exp_pos u).le

private lemma summable_pow_mul_exp_sq (k : ℕ) (hk : k ≤ 3) {y : ℝ} (hy0 : 0 < y) :
    Summable fun n : ℕ => if n = 0 then (0 : ℝ) else
      ((n : ℝ) * y) ^ k * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by
  let q : ℝ := Real.exp (-(Real.pi / 2) * y ^ 2)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (by positivity))
  refine (summable_geometric_of_lt_one hq_nn hq_lt1).of_nonneg_of_le
    (fun n => by split_ifs <;> positivity) fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hsplit : Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) =
        Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) *
          Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hp1 := pow_mul_exp_half_le_one hk (by positivity : 0 ≤ (n : ℝ) * y)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hprod_le := mul_le_mul_of_nonneg_left hn_sq (by positivity : 0 ≤ Real.pi / 2 * y ^ 2)
    have hp2 : Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) ≤ q ^ n := by
      rw [show q ^ n = Real.exp (-(Real.pi / 2) * y ^ 2 * (n : ℝ)) by
        dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
      apply Real.exp_le_exp.mpr
      have hL : -(Real.pi / 2) * ((n : ℝ) * y) ^ 2 = -(Real.pi / 2 * y ^ 2 * (n : ℝ) ^ 2) := by ring
      have hR : -(Real.pi / 2) * y ^ 2 * (n : ℝ) = -(Real.pi / 2 * y ^ 2 * (n : ℝ)) := by ring
      linarith
    calc
      ((n : ℝ) * y) ^ k * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)
          = (((n : ℝ) * y) ^ k * Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2)) *
              Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) := by rw [hsplit]; ring
      _ ≤ 1 * q ^ n := mul_le_mul hp1 hp2 (Real.exp_pos _).le zero_le_one
      _ = q ^ n := one_mul _

private lemma tsum_eq_sum_range_add_tsum_add {f : ℕ → ℝ} (hf : Summable f) (M : ℕ) :
    (∑' n : ℕ, f n) = (∑ n ∈ Finset.range M, f n) + ∑' r : ℕ, f (r + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h_shift : Summable fun r : ℕ => f (r + M) := hf.comp_injective (add_left_injective M)
    have h_eq : (∑' r : ℕ, f (r + 1 + M)) = ∑' r : ℕ, f (r + (M + 1)) :=
      tsum_congr fun r => by congr 1; omega
    rw [ih, Finset.sum_range_succ, add_assoc, h_shift.tsum_eq_zero_add, zero_add, h_eq]

private lemma tsum_pow_mul_exp_sq_le {k : ℕ} (hk : k ≤ 3) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else
      ((n : ℝ) * y) ^ k * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) ≤ 3 * y⁻¹ := by
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else
    ((n : ℝ) * y) ^ k * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)
  let M : ℕ := Nat.ceil y⁻¹
  have hyinv1 : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
  have hM_ge : y⁻¹ ≤ (M : ℝ) := Nat.le_ceil y⁻¹
  have hM_lt : (M : ℝ) < y⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hMy_ge1 : 1 ≤ (M : ℝ) * y := by
    calc
      1 = y⁻¹ * y := (inv_mul_cancel₀ hy0.ne').symm
      _ ≤ (M : ℝ) * y := mul_le_mul_of_nonneg_right hM_ge hy0.le
  have hfn_le : ∀ n : ℕ, f n ≤ Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [f, hn, ↓reduceIte]
      have hsplit : Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) =
          Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) *
            Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      calc
        ((n : ℝ) * y) ^ k * Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) *
            Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2)
            ≤ 1 * Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) :=
              mul_le_mul_of_nonneg_right (pow_mul_exp_half_le_one hk (by positivity))
                (Real.exp_pos _).le
        _ = Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) := one_mul _
  let q : ℝ := Real.exp (-(Real.pi / 2) * y)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (by positivity))
  have htail_bd : ∀ r : ℕ, f (r + (M + 1)) ≤ q * q ^ r := by
    intro r
    have hsq : (((r + (M + 1) : ℕ) : ℝ) * y) ^ 2 ≥ ((r + 1 : ℕ) : ℝ) * y := by
      have hry_nn : 0 ≤ ((r + 1 : ℕ) : ℝ) * y := by positivity
      calc
        (((r + (M + 1) : ℕ) : ℝ) * y) ^ 2
            = ((M : ℝ) * y + ((r + 1 : ℕ) : ℝ) * y) ^ 2 := by push_cast; ring
        _ ≥ 2 * ((M : ℝ) * y) * (((r + 1 : ℕ) : ℝ) * y) := by
            nlinarith [sq_nonneg ((M : ℝ) * y), sq_nonneg (((r + 1 : ℕ) : ℝ) * y)]
        _ ≥ 2 * 1 * (((r + 1 : ℕ) : ℝ) * y) := by gcongr
        _ ≥ ((r + 1 : ℕ) : ℝ) * y := by linarith
    have hexp_le : Real.exp (-(Real.pi / 2) * (((r + (M + 1) : ℕ) : ℝ) * y) ^ 2) ≤
        q * q ^ r := by
      calc
        Real.exp (-(Real.pi / 2) * (((r + (M + 1) : ℕ) : ℝ) * y) ^ 2)
            ≤ Real.exp (-(Real.pi / 2) * (((r + 1 : ℕ) : ℝ) * y)) := by
              apply Real.exp_le_exp.mpr
              nlinarith [Real.pi_pos]
        _ = q * q ^ r := by
              dsimp only [q]
              rw [← Real.exp_nat_mul, ← Real.exp_add]
              congr 1; push_cast; ring
    exact (hfn_le (r + (M + 1))).trans hexp_le
  have hgeom : Summable fun r : ℕ => q * q ^ r := (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left q
  have htail_sum : Summable fun r : ℕ => f (r + (M + 1)) :=
    hgeom.of_nonneg_of_le (fun r => by dsimp only [f]; split_ifs <;> positivity) htail_bd
  have hf_sum : Summable f := (summable_nat_add_iff (M + 1)).mp htail_sum
  rw [tsum_eq_sum_range_add_tsum_add hf_sum (M + 1)]
  have hhead : ∑ n ∈ Finset.range (M + 1), f n ≤ 2 * y⁻¹ := by
    have hdrop0 : ∑ n ∈ Finset.range (M + 1), f n = ∑ n ∈ Finset.Icc 1 M, f n := by
      have hsub : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      simp [f]
    rw [hdrop0]
    calc
      ∑ n ∈ Finset.Icc 1 M, f n ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact (hfn_le n).trans (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))
      _ = (M : ℝ) := by simp
      _ ≤ y⁻¹ + 1 := hM_lt.le
      _ ≤ 2 * y⁻¹ := by linarith
  have htail : ∑' r : ℕ, f (r + (M + 1)) ≤ y⁻¹ := by
    calc
      ∑' r : ℕ, f (r + (M + 1)) ≤ ∑' r : ℕ, q * q ^ r := htail_sum.tsum_le_tsum htail_bd hgeom
      _ = q / (1 - q) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1, div_eq_mul_inv]
      _ ≤ ((Real.pi / 2) * y)⁻¹ := by
            dsimp only [q]
            rw [neg_mul]
            exact inv_exp_sub_one_le (by positivity)
      _ ≤ y⁻¹ := by
            apply inv_anti₀ hy0
            have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
            nlinarith
  linarith

private lemma tsum_quartic_exp_ge_one {A : ℝ} (hA : 1 ≤ A) :
    (∑' u : ℕ, if u = 0 then (0 : ℝ) else Real.exp (-(Real.pi / 2) * (A * (u : ℝ) ^ 2) ^ 2)) ≤
      2 * Real.exp (-(Real.pi / 2) * A) := by
  let q : ℝ := Real.exp (-(Real.pi / 2))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hq_le_half : q ≤ 1 / 2 := by
    have h1 : 2 ≤ 1 + Real.pi / 2 := by linarith [Real.two_le_pi]
    have h2 : 2 ≤ Real.exp (Real.pi / 2) := by linarith [Real.add_one_le_exp (Real.pi / 2)]
    dsimp only [q]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  let f : ℕ → ℝ := fun u => if u = 0 then 0 else Real.exp (-(Real.pi / 2) * (A * (u : ℝ) ^ 2) ^ 2)
  let g : ℕ → ℝ := fun u => if u = 0 then 0 else Real.exp (-(Real.pi / 2) * A) * q ^ (u - 1)
  have hfg : ∀ u : ℕ, f u ≤ g u := by
    intro u
    by_cases hu : u = 0
    · simp [f, g, hu]
    · simp only [f, g, hu, ↓reduceIte]
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu
      have hu4 : (u : ℝ) ≤ (u : ℝ) ^ 4 := by
        have h1 : 1 ≤ (u : ℝ) ^ 3 := one_le_pow₀ hu1
        nlinarith
      have hA2 : A ≤ A ^ 2 := by nlinarith
      have hpow_ge : A + ((u - 1 : ℕ) : ℝ) ≤ (A * (u : ℝ) ^ 2) ^ 2 := by
        have h1 : (A * (u : ℝ) ^ 2) ^ 2 = A ^ 2 * (u : ℝ) ^ 4 := by ring
        have h2 : A ^ 2 * (u : ℝ) ≤ A ^ 2 * (u : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hu4 (sq_nonneg A)
        have h3 : A + ((u - 1 : ℕ) : ℝ) ≤ A ^ 2 * (u : ℝ) := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hu), Nat.cast_one]
          nlinarith
        linarith
      calc
        Real.exp (-(Real.pi / 2) * (A * (u : ℝ) ^ 2) ^ 2)
            ≤ Real.exp (-(Real.pi / 2) * (A + ((u - 1 : ℕ) : ℝ))) := by
              apply Real.exp_le_exp.mpr
              nlinarith [Real.pi_pos]
        _ = Real.exp (-(Real.pi / 2) * A) * q ^ (u - 1) := by
              dsimp only [q]
              rw [← Real.exp_nat_mul, ← Real.exp_add]
              congr 1; ring
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left
      (Real.exp (-(Real.pi / 2) * A))).congr fun k => ?_
    simp [g]
  have hf_sum : Summable f := hg_sum.of_nonneg_of_le (fun u => by dsimp [f]; split_ifs <;> positivity) hfg
  calc
    ∑' u : ℕ, f u ≤ ∑' u : ℕ, g u := hf_sum.tsum_le_tsum hfg hg_sum
    _ = ∑' k : ℕ, g (k + 1) := by rw [hg_sum.tsum_eq_zero_add]; simp [g]
    _ = Real.exp (-(Real.pi / 2) * A) * (1 - q)⁻¹ := by
          simp only [g, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, tsum_mul_left,
            tsum_geometric_of_lt_one hq_nn hq_lt1]
    _ ≤ Real.exp (-(Real.pi / 2) * A) * 2 := by
          gcongr
          rw [← one_div, div_le_iff₀ (by linarith)]
          linarith
    _ = 2 * Real.exp (-(Real.pi / 2) * A) := by ring

private lemma tsum_quartic_exp_lt_one {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    (∑' u : ℕ, if u = 0 then (0 : ℝ) else Real.exp (-(Real.pi / 2) * (A * (u : ℝ) ^ 2) ^ 2)) ≤
      3 / Real.sqrt A := by
  let f : ℕ → ℝ := fun u => if u = 0 then 0 else Real.exp (-(Real.pi / 2) * (A * (u : ℝ) ^ 2) ^ 2)
  have hsqA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA0
  have hsqA_lt1 : Real.sqrt A < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hA1)
  have hinv_gt1 : 1 < (Real.sqrt A)⁻¹ := (one_lt_inv₀ hsqA_pos).mpr hsqA_lt1
  have hsqrt_inv : Real.sqrt A⁻¹ = (Real.sqrt A)⁻¹ := Real.sqrt_inv A
  let L : ℕ := Nat.floor (Real.sqrt A⁻¹) + 1
  have hL_gt : Real.sqrt A⁻¹ < (L : ℝ) := by
    push_cast [L]
    exact Nat.lt_floor_add_one (Real.sqrt A⁻¹)
  have hL_le : (L : ℝ) - 1 ≤ Real.sqrt A⁻¹ := by
    push_cast [L]
    linarith [Nat.floor_le (Real.sqrt_nonneg A⁻¹)]
  have hL_ge1 : 1 ≤ L := by omega
  have hAL2 : 1 ≤ A * (L : ℝ) ^ 2 := by
    have h1 : A⁻¹ ≤ (L : ℝ) ^ 2 := by
      have hsq : Real.sqrt A⁻¹ ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL_gt.le 2
      rwa [Real.sq_sqrt (inv_nonneg.mpr hA0.le)] at hsq
    calc
      1 = A * A⁻¹ := (mul_inv_cancel₀ hA0.ne').symm
      _ ≤ A * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 hA0.le
  have hAL : Real.sqrt A ≤ A * (L : ℝ) := by
    have h1 : Real.sqrt A⁻¹ ≤ (L : ℝ) := hL_gt.le
    calc
      Real.sqrt A = Real.sqrt A * 1 := (mul_one _).symm
      _ = Real.sqrt A * (Real.sqrt A * (Real.sqrt A)⁻¹) := by rw [mul_inv_cancel₀ hsqA_pos.ne']
      _ = (Real.sqrt A * Real.sqrt A) * (Real.sqrt A)⁻¹ := by ring
      _ = A * Real.sqrt A⁻¹ := by rw [Real.mul_self_sqrt hA0.le, hsqrt_inv]
      _ ≤ A * (L : ℝ) := mul_le_mul_of_nonneg_left h1 hA0.le
  let q : ℝ := Real.exp (-(Real.pi / 2) * Real.sqrt A)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (by positivity))
  have htail_bd : ∀ k : ℕ, f (k + L) ≤ q ^ k := by
    intro k
    have hne : k + L ≠ 0 := by omega
    simp only [f, hne, ↓reduceIte]
    have hquad : 1 + Real.sqrt A * (k : ℝ) ≤ A * ((k + L : ℕ) : ℝ) ^ 2 := by
      have hkL : (L : ℝ) ^ 2 + (L : ℝ) * (k : ℝ) ≤ ((k + L : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [sq_nonneg (k : ℝ), show (0 : ℝ) ≤ L * k by positivity]
      calc
        1 + Real.sqrt A * (k : ℝ) ≤ A * (L : ℝ) ^ 2 + (A * (L : ℝ)) * (k : ℝ) := by gcongr
        _ = A * ((L : ℝ) ^ 2 + (L : ℝ) * (k : ℝ)) := by ring
        _ ≤ A * ((k + L : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hkL hA0.le
    have h4 : Real.sqrt A * (k : ℝ) ≤ (A * ((k + L : ℕ) : ℝ) ^ 2) ^ 2 := by
      have hge1 : 1 ≤ A * ((k + L : ℕ) : ℝ) ^ 2 := by nlinarith [show 0 ≤ Real.sqrt A * (k : ℝ) by positivity]
      have hsq : A * ((k + L : ℕ) : ℝ) ^ 2 ≤ (A * ((k + L : ℕ) : ℝ) ^ 2) ^ 2 := by nlinarith
      nlinarith
    calc
      Real.exp (-(Real.pi / 2) * (A * ((k + L : ℕ) : ℝ) ^ 2) ^ 2)
          ≤ Real.exp (-(Real.pi / 2) * (Real.sqrt A * (k : ℝ))) := by
            apply Real.exp_le_exp.mpr
            nlinarith [Real.pi_pos]
      _ = q ^ k := by
            dsimp only [q]
            rw [← Real.exp_nat_mul]
            congr 1; ring
  have hgeom : Summable fun k : ℕ => q ^ k := summable_geometric_of_lt_one hq_nn hq_lt1
  have htail_sum : Summable fun k : ℕ => f (k + L) :=
    hgeom.of_nonneg_of_le (fun k => by by_cases hk : k + L = 0 <;> simp [f, hk]; positivity) htail_bd
  have hf_sum : Summable f := (summable_nat_add_iff L).mp htail_sum
  rw [tsum_eq_sum_range_add_tsum_add hf_sum L]
  have hhead : ∑ u ∈ Finset.range L, f u ≤ 1 / Real.sqrt A := by
    have hsub : Finset.range L = insert 0 (Finset.Ico 1 L) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsub, Finset.sum_insert (by simp)]
    simp only [f, ↓reduceIte, zero_add]
    calc
      ∑ u ∈ Finset.Ico 1 L, (if u = 0 then 0 else Real.exp (-(Real.pi / 2) * (A * (u : ℝ) ^ 2) ^ 2))
          ≤ ∑ _u ∈ Finset.Ico 1 L, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hu0 : u ≠ 0 := by have := (Finset.mem_Ico.mp hu).1; omega
            simp only [hu0, ↓reduceIte]
            exact Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
      _ = ((L - 1 : ℕ) : ℝ) := by simp
      _ = (L : ℝ) - 1 := by rw [Nat.cast_sub hL_ge1, Nat.cast_one]
      _ ≤ Real.sqrt A⁻¹ := hL_le
      _ = 1 / Real.sqrt A := by rw [hsqrt_inv, one_div]
  have htail : ∑' k : ℕ, f (k + L) ≤ 2 / Real.sqrt A := by
    calc
      ∑' k : ℕ, f (k + L) ≤ ∑' k : ℕ, q ^ k := htail_sum.tsum_le_tsum htail_bd hgeom
      _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq_nn hq_lt1
      _ = 1 + q / (1 - q) := by field_simp [(sub_pos.mpr hq_lt1).ne']; ring
      _ ≤ 1 + ((Real.pi / 2) * Real.sqrt A)⁻¹ := by
            gcongr
            dsimp only [q]
            rw [neg_mul]
            exact inv_exp_sub_one_le (by positivity)
      _ ≤ 1 / Real.sqrt A + 1 / Real.sqrt A := by
            have h1 : 1 ≤ 1 / Real.sqrt A := by rw [one_div]; exact hinv_gt1.le
            have h2 : ((Real.pi / 2) * Real.sqrt A)⁻¹ ≤ 1 / Real.sqrt A := by
              rw [one_div]
              apply inv_anti₀ hsqA_pos
              have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
              nlinarith
            linarith
      _ = 2 / Real.sqrt A := by ring
  calc
    (∑ n ∈ Finset.range L, f n) + ∑' r : ℕ, f (r + L)
        ≤ 1 / Real.sqrt A + 2 / Real.sqrt A := add_le_add hhead htail
    _ = 3 / Real.sqrt A := by ring

private lemma tsum_quartic_sq_sum_le {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∑' s : ℕ, if s = 0 then (0 : ℝ) else
      (∑' u : ℕ, if u = 0 then (0 : ℝ) else
        Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)) ^ 2) ≤
      17 * y⁻¹ * (1 + Real.log y⁻¹) := by
  let g : ℕ → ℝ := fun s => if s = 0 then 0 else
    (∑' u : ℕ, if u = 0 then (0 : ℝ) else
      Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)) ^ 2
  let M : ℕ := Nat.floor y⁻¹
  have hyinv1 : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hyinv1
  have hM_le : (M : ℝ) ≤ y⁻¹ := Nat.floor_le (by positivity)
  have hM_gt : y⁻¹ < ((M + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one y⁻¹
  have hg_large : ∀ s : ℕ, M + 1 ≤ s →
      g s ≤ 4 * Real.exp (-Real.pi * (s : ℝ) * y) := by
    intro s hs
    have hs0 : s ≠ 0 := by omega
    have hsy_ge1 : 1 ≤ (s : ℝ) * y := by
      have hs_ge : ((M + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have h1 : y⁻¹ ≤ (s : ℝ) := hM_gt.le.trans hs_ge
      calc
        1 = y⁻¹ * y := (inv_mul_cancel₀ hy0.ne').symm
        _ ≤ (s : ℝ) * y := mul_le_mul_of_nonneg_right h1 hy0.le
    simp only [g, hs0, ↓reduceIte]
    have hinner := tsum_quartic_exp_ge_one hsy_ge1
    have hsq : (∑' u : ℕ, if u = 0 then (0 : ℝ) else
        Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)) ^ 2 ≤
        (2 * Real.exp (-(Real.pi / 2) * ((s : ℝ) * y))) ^ 2 :=
      pow_le_pow_left₀ (tsum_nonneg fun u => by split_ifs <;> positivity) hinner 2
    calc
      (∑' u : ℕ, if u = 0 then (0 : ℝ) else
          Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)) ^ 2
          ≤ (2 * Real.exp (-(Real.pi / 2) * ((s : ℝ) * y))) ^ 2 := hsq
      _ = 4 * Real.exp (-Real.pi * (s : ℝ) * y) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            norm_num; ring_nf
  have hg_small : ∀ s ∈ Finset.Icc 1 M, g s ≤ 9 * y⁻¹ * (1 / (s : ℝ)) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsM : s ≤ M := (Finset.mem_Icc.mp hs).2
    have hs0 : s ≠ 0 := by omega
    have hsy_pos : 0 < (s : ℝ) * y := by positivity
    simp only [g, hs0, ↓reduceIte]
    by_cases hge1 : 1 ≤ (s : ℝ) * y
    · have hinner := tsum_quartic_exp_ge_one hge1
      have hsq : (∑' u : ℕ, if u = 0 then (0 : ℝ) else
          Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)) ^ 2 ≤
          4 * Real.exp (-Real.pi * ((s : ℝ) * y)) := by
        have h := pow_le_pow_left₀ (tsum_nonneg fun u => by split_ifs <;> positivity) hinner 2
        calc
          _ ≤ (2 * Real.exp (-(Real.pi / 2) * ((s : ℝ) * y))) ^ 2 := h
          _ = 4 * Real.exp (-Real.pi * ((s : ℝ) * y)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
      have hexp1 : Real.exp (-Real.pi * ((s : ℝ) * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
      have hsy_le1 : (s : ℝ) * y ≤ 1 := by
        have : (s : ℝ) ≤ y⁻¹ := (by exact_mod_cast hsM : (s : ℝ) ≤ M).trans hM_le
        calc
          (s : ℝ) * y ≤ y⁻¹ * y := mul_le_mul_of_nonneg_right this hy0.le
          _ = 1 := inv_mul_cancel₀ hy0.ne'
      have hinv_ge : 1 ≤ y⁻¹ * (1 / (s : ℝ)) := by
        have : y⁻¹ * (1 / (s : ℝ)) = ((s : ℝ) * y)⁻¹ := by field_simp [hy0.ne']
        rw [this]
        exact (one_le_inv₀ hsy_pos).mpr hsy_le1
      nlinarith
    · push Not at hge1
      have hinner := tsum_quartic_exp_lt_one hsy_pos hge1
      have hsq : (∑' u : ℕ, if u = 0 then (0 : ℝ) else
          Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)) ^ 2 ≤
          (3 / Real.sqrt ((s : ℝ) * y)) ^ 2 :=
        pow_le_pow_left₀ (tsum_nonneg fun u => by split_ifs <;> positivity) hinner 2
      have hsq_eq : (3 / Real.sqrt ((s : ℝ) * y)) ^ 2 = 9 * y⁻¹ * (1 / (s : ℝ)) := by
        rw [div_pow, Real.sq_sqrt hsy_pos.le]
        norm_num
        field_simp [hy0.ne']
      linarith
  let q : ℝ := Real.exp (-Real.pi * y)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (by positivity))
  have htail_bd : ∀ k : ℕ, g (k + (M + 1)) ≤ 4 * q ^ k := by
    intro k
    have h1 := hg_large (k + (M + 1)) (by omega)
    have h2 : Real.exp (-Real.pi * ((k + (M + 1) : ℕ) : ℝ) * y) ≤ q ^ k := by
      have hk_le : (k : ℝ) * y ≤ ((k + (M + 1) : ℕ) : ℝ) * y := by
        push_cast; nlinarith [hy0.le]
      calc
        Real.exp (-Real.pi * ((k + (M + 1) : ℕ) : ℝ) * y)
            ≤ Real.exp (-Real.pi * ((k : ℝ) * y)) := by
              apply Real.exp_le_exp.mpr
              nlinarith [Real.pi_pos]
        _ = q ^ k := by
              dsimp only [q]
              rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  have hgeom : Summable fun k : ℕ => 4 * q ^ k := (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left 4
  have htail_sum : Summable fun k : ℕ => g (k + (M + 1)) :=
    hgeom.of_nonneg_of_le (fun k => by
      have hk0 : k + (M + 1) ≠ 0 := by omega
      dsimp only [g]
      simp only [hk0, ↓reduceIte]
      positivity) htail_bd
  have hg_sum : Summable g := (summable_nat_add_iff (M + 1)).mp htail_sum
  rw [tsum_eq_sum_range_add_tsum_add hg_sum (M + 1)]
  have hhead : ∑ s ∈ Finset.range (M + 1), g s ≤ 9 * y⁻¹ * (1 + Real.log y⁻¹) := by
    have hsub : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsub, Finset.sum_insert (by simp)]
    simp only [g, ↓reduceIte, zero_add]
    calc
      ∑ s ∈ Finset.Icc 1 M, g s ≤ ∑ s ∈ Finset.Icc 1 M, (9 * y⁻¹ * (1 / (s : ℝ))) :=
        Finset.sum_le_sum fun s hs => hg_small s hs
      _ = 9 * y⁻¹ * ∑ s ∈ Finset.Icc 1 M, (1 / (s : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 9 * y⁻¹ * (1 + Real.log (M : ℝ)) := by
            gcongr
            exact harmonic_sum_le_one_add_log M hM1
      _ ≤ 9 * y⁻¹ * (1 + Real.log y⁻¹) := by
            gcongr
  have htail : ∑' k : ℕ, g (k + (M + 1)) ≤ 8 * y⁻¹ := by
    calc
      ∑' k : ℕ, g (k + (M + 1)) ≤ ∑' k : ℕ, 4 * q ^ k := htail_sum.tsum_le_tsum htail_bd hgeom
      _ = 4 * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
      _ = 4 * (1 + q / (1 - q)) := by congr 1; field_simp [(sub_pos.mpr hq_lt1).ne']; ring
      _ ≤ 4 * (1 + (Real.pi * y)⁻¹) := by
            gcongr
            dsimp only [q]
            rw [neg_mul]
            exact inv_exp_sub_one_le (by positivity)
      _ ≤ 4 * (y⁻¹ + y⁻¹) := by
            have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
            have hpi_y : (Real.pi * y)⁻¹ ≤ y⁻¹ := inv_anti₀ hy0 (by nlinarith)
            gcongr
      _ = 8 * y⁻¹ := by ring
  have hlog_nn : 0 ≤ Real.log y⁻¹ := Real.log_nonneg hyinv1
  nlinarith [show (8 : ℝ) * y⁻¹ ≤ 8 * y⁻¹ * (1 + Real.log y⁻¹) by nlinarith]

def oddSqrt (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2)

def corePart (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors.filter (fun p => Odd (k.factorization p)), p

private lemma oddSqrt_pos (k : ℕ) : 0 < oddSqrt k :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private lemma corePart_pos (k : ℕ) : 0 < corePart k :=
  Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma corePart_squarefree (k : ℕ) : Squarefree (corePart k) :=
  squarefree_prod_primes _ fun _p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma corePart_mul_oddSqrt_sq {k : ℕ} (hk : k ≠ 0) :
    corePart k * (oddSqrt k) ^ 2 = k := by
  calc
    corePart k * (oddSqrt k) ^ 2
        = (∏ p ∈ k.primeFactors, if Odd (k.factorization p) then p else 1) *
            ∏ p ∈ k.primeFactors, p ^ (2 * (k.factorization p / 2)) := by
          dsimp only [corePart, oddSqrt]
          rw [Finset.prod_filter, ← Finset.prod_pow]
          congr 1
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul, mul_comm]
    _ = ∏ p ∈ k.primeFactors,
          ((if Odd (k.factorization p) then p else 1) * p ^ (2 * (k.factorization p / 2))) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ p ∈ k.primeFactors, p ^ (k.factorization p) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          by_cases ho : Odd (k.factorization p)
          · simp only [ho, ↓reduceIte]
            rw [← pow_succ']
            have h1 : 2 * (k.factorization p / 2) + 1 = k.factorization p := by
              obtain ⟨m, hm⟩ := ho
              omega
            rw [h1]
          · simp only [ho, ↓reduceIte, one_mul]
            have he : Even (k.factorization p) := Nat.not_odd_iff_even.mp ho
            have h2 : 2 * (k.factorization p / 2) = k.factorization p := by
              obtain ⟨m, hm⟩ := he
              omega
            rw [h2]
    _ = k := by
          rw [← Nat.support_factorization k]
          exact Nat.prod_factorization_pow_eq_self hk

private lemma corePart_oddPart_eq_of_isSquare_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hsq : IsSquare (oddPart (m * n))) :
    corePart (oddPart m) = corePart (oddPart n) := by
  set k₁ := oddPart m
  set k₂ := oddPart n
  have hk1 : k₁ ≠ 0 := (oddPart_odd hm).pos.ne'
  have hk2 : k₂ ≠ 0 := (oddPart_odd hn).pos.ne'
  set s₁ := corePart k₁
  set s₂ := corePart k₂
  set u₁ := oddSqrt k₁
  set u₂ := oddSqrt k₂
  have hs1 : s₁ ≠ 0 := (corePart_pos k₁).ne'
  have hs2 : s₂ ≠ 0 := (corePart_pos k₂).ne'
  have hu1 : u₁ ≠ 0 := (oddSqrt_pos k₁).ne'
  have hu2 : u₂ ≠ 0 := (oddSqrt_pos k₂).ne'
  have h1 : s₁ * u₁ ^ 2 = k₁ := corePart_mul_oddSqrt_sq hk1
  have h2 : s₂ * u₂ ^ 2 = k₂ := corePart_mul_oddSqrt_sq hk2
  rcases hsq with ⟨w, hw⟩
  have hk12_eq : k₁ * k₂ = w ^ 2 := by
    rw [← oddPart_mul, hw, sq]
  have hw0 : w ≠ 0 := by
    intro hw0
    subst hw0
    simp at hk12_eq
    rcases hk12_eq with h | h
    · exact hk1 h
    · exact hk2 h
  have hbig : s₁ * s₂ * (u₁ * u₂) ^ 2 = w ^ 2 := by
    calc
      s₁ * s₂ * (u₁ * u₂) ^ 2 = (s₁ * u₁ ^ 2) * (s₂ * u₂ ^ 2) := by ring
      _ = k₁ * k₂ := by rw [h1, h2]
      _ = w ^ 2 := hk12_eq
  have hfac_eq : ∀ p : ℕ, s₁.factorization p = s₂.factorization p := by
    intro p
    by_cases hp : p.Prime
    · have hf_lhs : (s₁ * s₂ * (u₁ * u₂) ^ 2).factorization p =
          s₁.factorization p + s₂.factorization p + 2 * (u₁ * u₂).factorization p := by
        rw [Nat.factorization_mul (mul_ne_zero hs1 hs2) (pow_ne_zero 2 (mul_ne_zero hu1 hu2)),
          Nat.factorization_mul hs1 hs2, Nat.factorization_pow]
        simp [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have hf_rhs : (w ^ 2).factorization p = 2 * w.factorization p := by
        rw [Nat.factorization_pow]
        simp [Finsupp.smul_apply, smul_eq_mul]
      have h_eq : s₁.factorization p + s₂.factorization p + 2 * (u₁ * u₂).factorization p =
          2 * w.factorization p := by
        rw [← hf_lhs, ← hf_rhs, hbig]
      have hs1_le : s₁.factorization p ≤ 1 := by
        by_contra! hgt
        have hd2 : p * p ∣ s₁ := by
          rw [← sq]
          exact hp.pow_dvd_iff_le_factorization hs1 |>.mpr hgt
        exact hp.ne_one (Nat.isUnit_iff.mp (corePart_squarefree k₁ p hd2))
      have hs2_le : s₂.factorization p ≤ 1 := by
        by_contra! hgt
        have hd2 : p * p ∣ s₂ := by
          rw [← sq]
          exact hp.pow_dvd_iff_le_factorization hs2 |>.mpr hgt
        exact hp.ne_one (Nat.isUnit_iff.mp (corePart_squarefree k₂ p hd2))
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hp, Nat.factorization_eq_zero_of_not_prime s₂ hp]
  have hfac_full : s₁.factorization = s₂.factorization := Finsupp.ext hfac_eq
  exact Nat.factorization_inj hs1 hs2 hfac_full

private lemma summable_liuTheta_norm_of_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {j : ℕ} (hj : j ≤ 1) {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ =>
      ‖if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
        Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)‖ := by
  let q : ℝ := Real.exp (-(Real.pi / 2) * y ^ 2)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (by positivity))
  refine (summable_geometric_of_lt_one hq_nn hq_lt1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) * y)]
    have hexp : ‖Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)‖ =
        Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by
      rw [show (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) =
        (((-Real.pi * ((n : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
    rw [hexp]
    have hsplit : Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) =
        Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) *
          Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hp1 : ((n : ℝ) * y) ^ j * Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) ≤ 1 :=
      pow_mul_exp_half_le_one (by omega) (by positivity)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hprod_le := mul_le_mul_of_nonneg_left hn_sq (by positivity : 0 ≤ Real.pi / 2 * y ^ 2)
    have hp2 : Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) ≤ q ^ n := by
      rw [show q ^ n = Real.exp (-(Real.pi / 2) * y ^ 2 * (n : ℝ)) by
        dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
      apply Real.exp_le_exp.mpr
      have hL : -(Real.pi / 2) * ((n : ℝ) * y) ^ 2 = -(Real.pi / 2 * y ^ 2 * (n : ℝ) ^ 2) := by ring
      have hR : -(Real.pi / 2) * y ^ 2 * (n : ℝ) = -(Real.pi / 2 * y ^ 2 * (n : ℝ)) := by ring
      linarith
    calc
      ‖a n‖ * ((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)
          = ‖a n‖ * (((n : ℝ) * y) ^ j * Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2)) *
              Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) := by rw [hsplit]; ring
      _ ≤ 1 * 1 * q ^ n := mul_le_mul (mul_le_mul (ha n) hp1 (by positivity) zero_le_one) hp2
          (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1 * 1)
      _ = q ^ n := by ring

private def jacobiThetaTerm (w : ℕ → ℂ) (j : ℕ) (y : ℝ) (d n : ℕ) : ℂ :=
  if n = 0 then 0 else w n * (jacobiSym (n : ℤ) d : ℂ) * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
    Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)

private def jacobiThetaPairSum (w : ℕ → ℂ) (j : ℕ) (y : ℝ) (D : Finset ℕ) (p : ℕ × ℕ) : ℝ :=
  ‖∑ d ∈ D, jacobiThetaTerm w j y d p.1 * star (jacobiThetaTerm w j y d p.2)‖

private lemma jacobiThetaPairSum_factor (w : ℕ → ℂ) (j : ℕ) (y : ℝ) (D : Finset ℕ)
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hy0 : 0 ≤ y) :
    jacobiThetaPairSum w j y D (m, n) =
      ‖w m * star (w n)‖ * ((m : ℝ) * y) ^ j * ((n : ℝ) * y) ^ j *
        Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2) * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) *
        ‖∑ d ∈ D, ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖ := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hsum_d : ∑ d ∈ D, jacobiThetaTerm w j y d m * star (jacobiThetaTerm w j y d n) =
      (w m * star (w n) * (((m : ℝ) * y : ℝ) : ℂ) ^ j * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
        Complex.exp (-Real.pi * (((m : ℝ) * y : ℝ) : ℂ) ^ 2) *
        Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)) *
        ∑ d ∈ D, ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [jacobiThetaTerm, hm0, hn0, ↓reduceIte]
    have hconj_ny : star (((n : ℝ) * y : ℝ) : ℂ) = (((n : ℝ) * y : ℝ) : ℂ) := by
      simp [RCLike.star_def]
    have hconj_exp : star (Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)) =
        Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) := by
      rw [show (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) =
        (((-Real.pi * ((n : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring]
      rw [Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
    have hconj_jac : star ((jacobiSym (n : ℤ) d : ℤ) : ℂ) = ((jacobiSym (n : ℤ) d : ℤ) : ℂ) := by
      simp
    simp only [star_mul, star_pow, hconj_ny, hconj_exp, hconj_jac]
    push_cast
    ring
  dsimp only [jacobiThetaPairSum]
  rw [hsum_d, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hy0),
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hy0)]
  have hexpm : ‖Complex.exp (-Real.pi * (((m : ℝ) * y : ℝ) : ℂ) ^ 2)‖ =
      Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2) := by
    rw [show (-Real.pi * (((m : ℝ) * y : ℝ) : ℂ) ^ 2) =
      (((-Real.pi * ((m : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  have hexpn : ‖Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)‖ =
      Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by
    rw [show (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) =
      (((-Real.pi * ((n : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  rw [hexpm, hexpn]

private noncomputable def diagUTerm (y : ℝ) (s u : ℕ) : ℝ :=
  if s = 0 ∨ u = 0 then 0 else Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)

private lemma diagUTerm_nonneg (y : ℝ) (s u : ℕ) : 0 ≤ diagUTerm y s u := by
  by_cases h : s = 0 ∨ u = 0
  · simp [diagUTerm, h]
  · simp [diagUTerm, h]; positivity

private noncomputable def diagTri (y : ℝ) (p : ℕ × ℕ × ℕ) : ℝ :=
  diagUTerm y p.1 p.2.1 * diagUTerm y p.1 p.2.2

private lemma diagTri_nonneg (y : ℝ) (p : ℕ × ℕ × ℕ) : 0 ≤ diagTri y p :=
  mul_nonneg (diagUTerm_nonneg y _ _) (diagUTerm_nonneg y _ _)

private noncomputable def diagBigG (y : ℝ) (q : Fin 4 × ℕ × ℕ × ℕ) : ℝ :=
  diagTri y q.2

private lemma diagBigG_nonneg (y : ℝ) (q : Fin 4 × ℕ × ℕ × ℕ) : 0 ≤ diagBigG y q :=
  diagTri_nonneg y q.2

private lemma diagUTerm_le_geom {y : ℝ} (s u : ℕ) :
    diagUTerm y s u ≤
      Real.exp (-(Real.pi / 4) * y ^ 2) ^ s * Real.exp (-(Real.pi / 4) * y ^ 2) ^ u := by
  by_cases hsu : s = 0 ∨ u = 0
  · simp [diagUTerm, hsu]; positivity
  · push Not at hsu
    simp only [diagUTerm, hsu.1, hsu.2, or_self, ↓reduceIte]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsu.1
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsu.2
    have h_ineq : (s : ℝ) + (u : ℝ) ≤ 2 * ((s : ℝ) * (u : ℝ) ^ 2) ^ 2 := by
      have hs_le : (s : ℝ) ≤ ((s : ℝ) * (u : ℝ) ^ 2) ^ 2 := by
        have : 1 ≤ (u : ℝ) ^ 4 := one_le_pow₀ hu1
        have h1 : 1 ≤ (s : ℝ) * (u : ℝ) ^ 4 := by nlinarith
        nlinarith
      have hu_le : (u : ℝ) ≤ ((s : ℝ) * (u : ℝ) ^ 2) ^ 2 := by
        have h1a : 1 ≤ (s : ℝ) ^ 2 := one_le_pow₀ hs1
        have h1b : 1 ≤ (u : ℝ) ^ 3 := one_le_pow₀ hu1
        have h1 : 1 ≤ (s : ℝ) ^ 2 * (u : ℝ) ^ 3 := by nlinarith
        nlinarith
      linarith
    have hpi_le : Real.pi / 4 * y ^ 2 * ((s : ℝ) + (u : ℝ)) ≤
        Real.pi / 2 * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2 := by
      calc Real.pi / 4 * y ^ 2 * ((s : ℝ) + (u : ℝ))
          ≤ Real.pi / 4 * y ^ 2 * (2 * ((s : ℝ) * (u : ℝ) ^ 2) ^ 2) := by
            gcongr
        _ = Real.pi / 2 * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2 := by ring
    calc
      Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)
          ≤ Real.exp (-(Real.pi / 4) * y ^ 2 * ((s : ℝ) + (u : ℝ))) := by
            apply Real.exp_le_exp.mpr
            linarith
      _ = Real.exp (-(Real.pi / 4) * y ^ 2) ^ s * Real.exp (-(Real.pi / 4) * y ^ 2) ^ u := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; ring

private lemma summable_diagTri {y : ℝ} (hy0 : 0 < y) : Summable (diagTri y) := by
  let r0 : ℝ := Real.exp (-(Real.pi / 4) * y ^ 2)
  have hr0_nn : 0 ≤ r0 := (Real.exp_pos _).le
  have hr0_lt1 : r0 < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (by positivity))
  have hgeom_norm : Summable fun n : ℕ => ‖r0 ^ n‖ := by
    refine (summable_geometric_of_lt_one hr0_nn hr0_lt1).congr fun n => ?_
    exact (Real.norm_of_nonneg (pow_nonneg hr0_nn n)).symm
  have hprod_uv : Summable fun p : ℕ × ℕ => r0 ^ p.1 * r0 ^ p.2 :=
    summable_mul_of_summable_norm hgeom_norm hgeom_norm
  have hprod_uv_norm : Summable fun p : ℕ × ℕ => ‖r0 ^ p.1 * r0 ^ p.2‖ :=
    hprod_uv.congr fun p => (Real.norm_of_nonneg (by positivity)).symm
  have hprod_suv : Summable fun p : ℕ × ℕ × ℕ => r0 ^ p.1 * (r0 ^ p.2.1 * r0 ^ p.2.2) :=
    summable_mul_of_summable_norm hgeom_norm hprod_uv_norm
  refine hprod_suv.of_nonneg_of_le (diagTri_nonneg y) fun p => ?_
  have h1 := diagUTerm_le_geom (y := y) p.1 p.2.1
  have h2 := diagUTerm_le_geom (y := y) p.1 p.2.2
  have hrs : r0 ^ p.1 ≤ 1 := pow_le_one₀ hr0_nn hr0_lt1.le
  calc
    diagTri y p
        = diagUTerm y p.1 p.2.1 * diagUTerm y p.1 p.2.2 := rfl
    _ ≤ (r0 ^ p.1 * r0 ^ p.2.1) * (r0 ^ p.1 * r0 ^ p.2.2) :=
          mul_le_mul h1 h2 (diagUTerm_nonneg y _ _) (by positivity)
    _ = (r0 ^ p.1 * r0 ^ p.1) * (r0 ^ p.2.1 * r0 ^ p.2.2) := by ring
    _ ≤ (1 * r0 ^ p.1) * (r0 ^ p.2.1 * r0 ^ p.2.2) := by gcongr
    _ = r0 ^ p.1 * (r0 ^ p.2.1 * r0 ^ p.2.2) := by ring

private lemma summable_diagBigG {y : ℝ} (hy0 : 0 < y) : Summable (diagBigG y) := by
  have hfin4 : Summable fun _ : Fin 4 => ‖(1 : ℝ)‖ := (hasSum_fintype _).summable
  have htri : Summable fun p : ℕ × ℕ × ℕ => ‖diagTri y p‖ :=
    (summable_diagTri hy0).congr fun p => (Real.norm_of_nonneg (diagTri_nonneg y p)).symm
  have hmul : Summable fun q : Fin 4 × ℕ × ℕ × ℕ => (1 : ℝ) * diagTri y q.2 :=
    summable_mul_of_summable_norm hfin4 htri
  exact hmul.congr fun q => by simp [diagBigG]

private lemma tsum_diagBigG_le {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    y * ∑' q : Fin 4 × ℕ × ℕ × ℕ, diagBigG y q ≤ 68 * (1 + Real.log y⁻¹) := by
  let r0 : ℝ := Real.exp (-(Real.pi / 4) * y ^ 2)
  have hr0_nn : 0 ≤ r0 := (Real.exp_pos _).le
  have hr0_lt1 : r0 < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (by positivity))
  have hgeom_r0 : Summable fun n : ℕ => r0 ^ n := summable_geometric_of_lt_one hr0_nn hr0_lt1
  have htri_sum : Summable (diagTri y) := summable_diagTri hy0
  have hbigG_sum : Summable (diagBigG y) := summable_diagBigG hy0
  have h_s_inner : ∀ s : ℕ, Summable fun p : ℕ × ℕ => diagUTerm y s p.1 * diagUTerm y s p.2 := by
    intro s
    have h1 : Summable fun u : ℕ => diagUTerm y s u :=
      hgeom_r0.of_nonneg_of_le (diagUTerm_nonneg y s) fun u =>
        (diagUTerm_le_geom s u).trans (by
          have : r0 ^ s ≤ 1 := pow_le_one₀ hr0_nn hr0_lt1.le
          nlinarith [pow_nonneg hr0_nn u])
    exact summable_mul_of_summable_norm
      (h1.congr fun u => (Real.norm_of_nonneg (diagUTerm_nonneg y s u)).symm)
      (h1.congr fun u => (Real.norm_of_nonneg (diagUTerm_nonneg y s u)).symm)
  have h_eval_bigG : ∑' q : Fin 4 × ℕ × ℕ × ℕ, diagBigG y q =
      4 * ∑' s : ℕ, if s = 0 then (0 : ℝ) else
        (∑' u : ℕ, if u = 0 then (0 : ℝ) else
          Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)) ^ 2 := by
    have h1 : ∑' q : Fin 4 × ℕ × ℕ × ℕ, diagBigG y q =
        ∑' _ : Fin 4, ∑' p : ℕ × ℕ × ℕ, diagTri y p :=
      hbigG_sum.tsum_prod' (fun _ => htri_sum)
    have h2 : ∑' p : ℕ × ℕ × ℕ, diagTri y p =
        ∑' s : ℕ, ∑' p : ℕ × ℕ, diagUTerm y s p.1 * diagUTerm y s p.2 :=
      htri_sum.tsum_prod' h_s_inner
    rw [h1, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, h2]
    congr 1
    refine tsum_congr fun s => ?_
    by_cases hs : s = 0
    · simp [hs, diagUTerm]
    · have hu_sum : Summable fun u : ℕ => diagUTerm y s u :=
        hgeom_r0.of_nonneg_of_le (diagUTerm_nonneg y s) fun u =>
          (diagUTerm_le_geom s u).trans (by
            have : r0 ^ s ≤ 1 := pow_le_one₀ hr0_nn hr0_lt1.le
            nlinarith [pow_nonneg hr0_nn u])
      have hu_norm : Summable fun u : ℕ => ‖diagUTerm y s u‖ :=
        hu_sum.congr fun u => (Real.norm_of_nonneg (diagUTerm_nonneg y s u)).symm
      have hsq_tsum : (∑' u : ℕ, diagUTerm y s u) * (∑' u : ℕ, diagUTerm y s u) =
          ∑' p : ℕ × ℕ, diagUTerm y s p.1 * diagUTerm y s p.2 :=
        tsum_mul_tsum_of_summable_norm hu_norm hu_norm
      rw [← hsq_tsum, ← sq]
      simp [hs, diagUTerm]
  calc
    y * ∑' q : Fin 4 × ℕ × ℕ × ℕ, diagBigG y q
        = y * (4 * ∑' s : ℕ, if s = 0 then (0 : ℝ) else
            (∑' u : ℕ, if u = 0 then (0 : ℝ) else
              Real.exp (-(Real.pi / 2) * ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2)) ^ 2) := by
            rw [h_eval_bigG]
    _ ≤ y * (4 * (17 * y⁻¹ * (1 + Real.log y⁻¹))) := by
          gcongr; exact tsum_quartic_sq_sum_le hy0 hy1
    _ = 68 * (y * y⁻¹) * (1 + Real.log y⁻¹) := by ring
    _ = 68 * (1 + Real.log y⁻¹) := by rw [mul_inv_cancel₀ hy0.ne', mul_one]

private lemma jacobiThetaPairSum_diag_le (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    (D : Finset ℕ) (X : ℕ) (hDX : D.card ≤ X) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hF_sum : Summable (jacobiThetaPairSum w j y D)) :
    y * ∑' p : ℕ × ℕ,
        (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSquare (oddPart (p.1 * p.2)) then
          jacobiThetaPairSum w j y D p else 0) ≤
      272 * (X : ℝ) * (1 + Real.log y⁻¹) := by
  let F := jacobiThetaPairSum w j y D
  let Fdiag : ℕ × ℕ → ℝ := fun p =>
    if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSquare (oddPart (p.1 * p.2)) then F p else 0
  have hbigG_sum : Summable (diagBigG y) := summable_diagBigG hy0
  let DiagSet := {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSquare (oddPart (p.1 * p.2))}
  let injMap : DiagSet → Fin 4 × ℕ × ℕ × ℕ := fun p =>
    (⟨2 * (p.1.1.factorization 2 % 2) + (p.1.2.factorization 2 % 2), by omega⟩,
     corePart (oddPart p.1.1),
     2 ^ (p.1.1.factorization 2 / 2) * oddSqrt (oddPart p.1.1),
     2 ^ (p.1.2.factorization 2 / 2) * oddSqrt (oddPart p.1.2))
  have hinj : Function.Injective injMap := by
    rintro ⟨⟨m₁, n₁⟩, hm1, hn1, hsq1⟩ ⟨⟨m₂, n₂⟩, hm2, hn2, hsq2⟩ heq
    have h_core1 : corePart (oddPart m₁) = corePart (oddPart n₁) :=
      corePart_oddPart_eq_of_isSquare_mul (by omega) (by omega) hsq1
    have h_core2 : corePart (oddPart m₂) = corePart (oddPart n₂) :=
      corePart_oddPart_eq_of_isSquare_mul (by omega) (by omega) hsq2
    have h_rec : ∀ m : ℕ, m ≠ 0 →
        2 ^ (m.factorization 2 % 2) * corePart (oddPart m) *
          (2 ^ (m.factorization 2 / 2) * oddSqrt (oddPart m)) ^ 2 = m := by
      intro m hm
      have hodd : oddPart m ≠ 0 := (oddPart_odd hm).pos.ne'
      calc
        2 ^ (m.factorization 2 % 2) * corePart (oddPart m) *
            (2 ^ (m.factorization 2 / 2) * oddSqrt (oddPart m)) ^ 2
            = (2 ^ (m.factorization 2 % 2) * (2 ^ (m.factorization 2 / 2)) ^ 2) *
                (corePart (oddPart m) * (oddSqrt (oddPart m)) ^ 2) := by ring
        _ = 2 ^ (m.factorization 2 % 2 + 2 * (m.factorization 2 / 2)) * oddPart m := by
              rw [corePart_mul_oddSqrt_sq hodd, ← pow_mul, ← pow_add]; ring_nf
        _ = 2 ^ (m.factorization 2) * oddPart m := by congr 2; omega
        _ = m := two_pow_mul_oddPart m
    have hc : (injMap ⟨(m₁, n₁), hm1, hn1, hsq1⟩).1.1 =
        (injMap ⟨(m₂, n₂), hm2, hn2, hsq2⟩).1.1 := by rw [heq]
    dsimp only [injMap] at hc
    have he1 : m₁.factorization 2 % 2 = m₂.factorization 2 % 2 := by omega
    have he2 : n₁.factorization 2 % 2 = n₂.factorization 2 % 2 := by omega
    have hs : (injMap ⟨(m₁, n₁), hm1, hn1, hsq1⟩).2.1 =
        (injMap ⟨(m₂, n₂), hm2, hn2, hsq2⟩).2.1 := by rw [heq]
    have hu : (injMap ⟨(m₁, n₁), hm1, hn1, hsq1⟩).2.2.1 =
        (injMap ⟨(m₂, n₂), hm2, hn2, hsq2⟩).2.2.1 := by rw [heq]
    have hv : (injMap ⟨(m₁, n₁), hm1, hn1, hsq1⟩).2.2.2 =
        (injMap ⟨(m₂, n₂), hm2, hn2, hsq2⟩).2.2.2 := by rw [heq]
    have hm_eq : m₁ = m₂ := by
      calc
        m₁ = 2 ^ (m₁.factorization 2 % 2) * corePart (oddPart m₁) *
            (2 ^ (m₁.factorization 2 / 2) * oddSqrt (oddPart m₁)) ^ 2 := (h_rec m₁ (by omega)).symm
        _ = 2 ^ (m₂.factorization 2 % 2) * corePart (oddPart m₂) *
            (2 ^ (m₂.factorization 2 / 2) * oddSqrt (oddPart m₂)) ^ 2 := by
              dsimp only [injMap] at hs hu; rw [he1, hs, hu]
        _ = m₂ := h_rec m₂ (by omega)
    have hn_eq : n₁ = n₂ := by
      calc
        n₁ = 2 ^ (n₁.factorization 2 % 2) * corePart (oddPart n₁) *
            (2 ^ (n₁.factorization 2 / 2) * oddSqrt (oddPart n₁)) ^ 2 := (h_rec n₁ (by omega)).symm
        _ = 2 ^ (n₂.factorization 2 % 2) * corePart (oddPart n₂) *
            (2 ^ (n₂.factorization 2 / 2) * oddSqrt (oddPart n₂)) ^ 2 := by
              dsimp only [injMap] at hs hv
              rw [← h_core1, hs, h_core2] at *
              rw [he2, hv, h_core2]
        _ = n₂ := h_rec n₂ (by omega)
    exact Subtype.ext (Prod.ext hm_eq hn_eq)
  have hdiag_le_sub : ∀ p : DiagSet, F p.1 ≤ (X : ℝ) * diagBigG y (injMap p) := by
    rintro ⟨⟨m, n⟩, hm, hn, hsq⟩
    dsimp only [F]
    rw [jacobiThetaPairSum_factor w j y D m n hm hn hy0.le]
    have hw_le : ‖w m * star (w n)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      calc ‖w m‖ * ‖w n‖ ≤ 1 * 1 := mul_le_mul (hw m) (hw n) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hD_le : ‖∑ d ∈ D, ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖ ≤ (X : ℝ) := by
      calc
        ‖∑ d ∈ D, ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖
            ≤ ∑ d ∈ D, ‖((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ D, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d _ => ?_
              rw [Complex.norm_intCast]
              have hm1 : |jacobiSym (m : ℤ) d| ≤ 1 := by
                rcases jacobiSym.trichotomy (m : ℤ) d with h | h | h <;> simp [h]
              have hn1 : |jacobiSym (n : ℤ) d| ≤ 1 := by
                rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
              have hmn1 : |jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d| ≤ 1 := by
                rw [abs_mul]
                calc |jacobiSym (m : ℤ) d| * |jacobiSym (n : ℤ) d| ≤ 1 * 1 :=
                      mul_le_mul hm1 hn1 (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              exact_mod_cast hmn1
        _ = (D.card : ℝ) := by simp
        _ ≤ (X : ℝ) := by exact_mod_cast hDX
    have h_core1 := corePart_oddPart_eq_of_isSquare_mul (by omega) (by omega) hsq
    have hrec_m : 2 ^ (m.factorization 2 % 2) * corePart (oddPart m) *
        (2 ^ (m.factorization 2 / 2) * oddSqrt (oddPart m)) ^ 2 = m := by
      have hodd : oddPart m ≠ 0 := (oddPart_odd (by omega)).pos.ne'
      calc
        2 ^ (m.factorization 2 % 2) * corePart (oddPart m) *
            (2 ^ (m.factorization 2 / 2) * oddSqrt (oddPart m)) ^ 2
            = 2 ^ (m.factorization 2 % 2 + 2 * (m.factorization 2 / 2)) *
                (corePart (oddPart m) * (oddSqrt (oddPart m)) ^ 2) := by
              rw [mul_pow, ← pow_mul, mul_comm (m.factorization 2 / 2) 2, pow_add]; ring
        _ = 2 ^ (m.factorization 2) * oddPart m := by rw [corePart_mul_oddSqrt_sq hodd]; congr 2; omega
        _ = m := two_pow_mul_oddPart m
    have hrec_n : 2 ^ (n.factorization 2 % 2) * corePart (oddPart m) *
        (2 ^ (n.factorization 2 / 2) * oddSqrt (oddPart n)) ^ 2 = n := by
      rw [h_core1]
      have hodd : oddPart n ≠ 0 := (oddPart_odd (by omega)).pos.ne'
      calc
        2 ^ (n.factorization 2 % 2) * corePart (oddPart n) *
            (2 ^ (n.factorization 2 / 2) * oddSqrt (oddPart n)) ^ 2
            = 2 ^ (n.factorization 2 % 2 + 2 * (n.factorization 2 / 2)) *
                (corePart (oddPart n) * (oddSqrt (oddPart n)) ^ 2) := by
              rw [mul_pow, ← pow_mul, mul_comm (n.factorization 2 / 2) 2, pow_add]; ring
        _ = 2 ^ (n.factorization 2) * oddPart n := by rw [corePart_mul_oddSqrt_sq hodd]; congr 2; omega
        _ = n := two_pow_mul_oddPart n
    set s := corePart (oddPart m)
    set u := 2 ^ (m.factorization 2 / 2) * oddSqrt (oddPart m)
    set v := 2 ^ (n.factorization 2 / 2) * oddSqrt (oddPart n)
    have hs0 : s ≠ 0 := (corePart_pos _).ne'
    have hu0 : u ≠ 0 := (Nat.mul_pos (pow_pos (by norm_num) _) (oddSqrt_pos _)).ne'
    have hv0 : v ≠ 0 := (Nat.mul_pos (pow_pos (by norm_num) _) (oddSqrt_pos _)).ne'
    have hm_ge_su2 : (s : ℝ) * (u : ℝ) ^ 2 ≤ (m : ℝ) := by
      rw [← hrec_m]
      have h2e : 1 ≤ 2 ^ (m.factorization 2 % 2) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast (by nlinarith : s * u ^ 2 ≤ 2 ^ (m.factorization 2 % 2) * s * u ^ 2)
    have hn_ge_sv2 : (s : ℝ) * (v : ℝ) ^ 2 ≤ (n : ℝ) := by
      rw [← hrec_n]
      have h2e : 1 ≤ 2 ^ (n.factorization 2 % 2) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast (by nlinarith : s * v ^ 2 ≤ 2 ^ (n.factorization 2 % 2) * s * v ^ 2)
    have hm_term : ((m : ℝ) * y) ^ j * Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2) ≤ diagUTerm y s u := by
      have hsplit : Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2) =
          Real.exp (-(Real.pi / 2) * ((m : ℝ) * y) ^ 2) *
            Real.exp (-(Real.pi / 2) * ((m : ℝ) * y) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      have hp1 : ((m : ℝ) * y) ^ j * Real.exp (-(Real.pi / 2) * ((m : ℝ) * y) ^ 2) ≤ 1 :=
        pow_mul_exp_half_le_one (by omega) (by positivity)
      have hp2 : Real.exp (-(Real.pi / 2) * ((m : ℝ) * y) ^ 2) ≤ diagUTerm y s u := by
        simp only [diagUTerm, hs0, hu0, or_self, ↓reduceIte]
        apply Real.exp_le_exp.mpr
        have h1 : (s : ℝ) * y * (u : ℝ) ^ 2 ≤ (m : ℝ) * y := by
          calc (s : ℝ) * y * (u : ℝ) ^ 2 = ((s : ℝ) * (u : ℝ) ^ 2) * y := by ring
            _ ≤ (m : ℝ) * y := mul_le_mul_of_nonneg_right hm_ge_su2 hy0.le
        have hsq' : ((s : ℝ) * y * (u : ℝ) ^ 2) ^ 2 ≤ ((m : ℝ) * y) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [Real.pi_pos]
      calc ((m : ℝ) * y) ^ j * Real.exp (-(Real.pi / 2) * ((m : ℝ) * y) ^ 2) *
            Real.exp (-(Real.pi / 2) * ((m : ℝ) * y) ^ 2) ≤ 1 * diagUTerm y s u :=
            mul_le_mul hp1 hp2 (Real.exp_pos _).le zero_le_one
        _ = diagUTerm y s u := one_mul _
    have hn_term : ((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) ≤ diagUTerm y s v := by
      have hsplit : Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) =
          Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) *
            Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      have hp1 : ((n : ℝ) * y) ^ j * Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) ≤ 1 :=
        pow_mul_exp_half_le_one (by omega) (by positivity)
      have hp2 : Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) ≤ diagUTerm y s v := by
        simp only [diagUTerm, hs0, hv0, or_self, ↓reduceIte]
        apply Real.exp_le_exp.mpr
        have h1 : (s : ℝ) * y * (v : ℝ) ^ 2 ≤ (n : ℝ) * y := by
          calc (s : ℝ) * y * (v : ℝ) ^ 2 = ((s : ℝ) * (v : ℝ) ^ 2) * y := by ring
            _ ≤ (n : ℝ) * y := mul_le_mul_of_nonneg_right hn_ge_sv2 hy0.le
        have hsq' : ((s : ℝ) * y * (v : ℝ) ^ 2) ^ 2 ≤ ((n : ℝ) * y) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [Real.pi_pos]
      calc ((n : ℝ) * y) ^ j * Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) *
            Real.exp (-(Real.pi / 2) * ((n : ℝ) * y) ^ 2) ≤ 1 * diagUTerm y s v :=
            mul_le_mul hp1 hp2 (Real.exp_pos _).le zero_le_one
        _ = diagUTerm y s v := one_mul _
    have hsu_nn := diagUTerm_nonneg y s u
    have hsv_nn := diagUTerm_nonneg y s v
    calc
      ‖w m * star (w n)‖ * ((m : ℝ) * y) ^ j * ((n : ℝ) * y) ^ j *
          Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2) * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) *
          ‖∑ d ∈ D, ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖
          = ‖w m * star (w n)‖ *
              (((m : ℝ) * y) ^ j * Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2)) *
              (((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) *
              ‖∑ d ∈ D, ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖ := by ring
      _ ≤ 1 * diagUTerm y s u * diagUTerm y s v * (X : ℝ) := by gcongr
      _ = (X : ℝ) * diagBigG y (injMap ⟨(m, n), hm, hn, hsq⟩) := by
            dsimp only [diagBigG, diagTri, injMap, s, u, v]; ring
  have h_tsum_Fdiag : ∑' p : ℕ × ℕ, Fdiag p ≤ (X : ℝ) * ∑' q : Fin 4 × ℕ × ℕ × ℕ, diagBigG y q := by
    have h_ind : Fdiag = {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSquare (oddPart (p.1 * p.2))}.indicator F := by
      ext p; simp [Fdiag, Set.indicator_apply]
    have h_sub : ∑' p : ℕ × ℕ, Fdiag p = ∑' p : DiagSet, F p.1 := by
      rw [h_ind]; exact (tsum_subtype {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSquare (oddPart (p.1 * p.2))} F).symm
    rw [h_sub]
    have hcomp_sum : Summable (fun p : DiagSet => F p.1) := hF_sum.subtype _
    have h_inj_sum := tsum_comp_le_tsum_of_inj hbigG_sum (diagBigG_nonneg y) hinj
    have hle_sub : ∑' p : DiagSet, F p.1 ≤ ∑' p : DiagSet, (X : ℝ) * diagBigG y (injMap p) :=
      hcomp_sum.tsum_le_tsum hdiag_le_sub ((hbigG_sum.comp_injective hinj).mul_left (X : ℝ))
    rw [tsum_mul_left] at hle_sub
    exact hle_sub.trans (mul_le_mul_of_nonneg_left h_inj_sum (Nat.cast_nonneg X))
  have hlog_nn : 0 ≤ 1 + Real.log y⁻¹ :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_inv₀ hy0).mpr hy1))
  calc
    y * ∑' p : ℕ × ℕ, Fdiag p ≤ y * ((X : ℝ) * ∑' q, diagBigG y q) :=
          mul_le_mul_of_nonneg_left h_tsum_Fdiag hy0.le
    _ = (X : ℝ) * (y * ∑' q, diagBigG y q) := by ring
    _ ≤ (X : ℝ) * (68 * (1 + Real.log y⁻¹)) :=
          mul_le_mul_of_nonneg_left (tsum_diagBigG_le hy0 hy1) (Nat.cast_nonneg X)
    _ = 68 * (X : ℝ) * (1 + Real.log y⁻¹) := by ring
    _ ≤ 272 * (X : ℝ) * (1 + Real.log y⁻¹) := by gcongr; norm_num

private lemma jacobiThetaPairSum_off_le (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    {r : ℕ} (hr : r ∈ ({1, 3, 5, 7} : Finset ℕ)) (D : Finset ℕ) (X : ℕ)
    (hD : D = (Finset.Icc 1 X).filter (fun d => d % 8 = r))
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hFoff_sum : Summable (fun p : ℕ × ℕ =>
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ IsSquare (oddPart (p.1 * p.2)) then
        jacobiThetaPairSum w j y D p else 0)) :
    y * ∑' p : ℕ × ℕ,
        (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ IsSquare (oddPart (p.1 * p.2)) then
          jacobiThetaPairSum w j y D p else 0) ≤
      65536 * y⁻¹ ^ 2 * (1 + Real.log y⁻¹) := by
  let Foff : ℕ × ℕ → ℝ := fun p =>
    if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ IsSquare (oddPart (p.1 * p.2)) then
      jacobiThetaPairSum w j y D p else 0
  let phi : ℕ → ℝ := fun n =>
    if n = 0 then 0 else (1 + (n : ℝ) * y) ^ 3 * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)
  have hphi_le : ∑' n : ℕ, phi n ≤ 24 * y⁻¹ := by
    have hterm_eq : ∀ n : ℕ, phi n =
        (if n = 0 then 0 else ((n : ℝ) * y) ^ 0 * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) +
        3 * (if n = 0 then 0 else ((n : ℝ) * y) ^ 1 * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) +
        3 * (if n = 0 then 0 else ((n : ℝ) * y) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) +
        (if n = 0 then 0 else ((n : ℝ) * y) ^ 3 * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) := by
      intro n
      by_cases hn : n = 0 <;> simp [phi, hn]; ring
    have hs0 := summable_pow_mul_exp_sq 0 (by norm_num) hy0
    have hs1 := summable_pow_mul_exp_sq 1 (by norm_num) hy0
    have hs2 := summable_pow_mul_exp_sq 2 (by norm_num) hy0
    have hs3 := summable_pow_mul_exp_sq 3 (by norm_num) hy0
    have hb0 := tsum_pow_mul_exp_sq_le (k := 0) (by norm_num) hy0 hy1
    have hb1 := tsum_pow_mul_exp_sq_le (k := 1) (by norm_num) hy0 hy1
    have hb2 := tsum_pow_mul_exp_sq_le (k := 2) (by norm_num) hy0 hy1
    have hb3 := tsum_pow_mul_exp_sq_le (k := 3) (by norm_num) hy0 hy1
    simp_rw [hterm_eq]
    rw [((hs0.add (hs1.mul_left 3)).add (hs2.mul_left 3)).tsum_add hs3,
      (hs0.add (hs1.mul_left 3)).tsum_add (hs2.mul_left 3),
      hs0.tsum_add (hs1.mul_left 3), tsum_mul_left, tsum_mul_left]
    linarith
  have hphi_sum : Summable phi := by
    have hphi_le_max : ∀ n : ℕ, phi n ≤ 8 * ((if n = 0 then (0 : ℝ) else
        ((n : ℝ) * y) ^ 0 * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) +
        (if n = 0 then (0 : ℝ) else ((n : ℝ) * y) ^ 3 * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2))) := by
      intro n
      by_cases hn : n = 0
      · simp [phi, hn]
      · simp only [phi, hn, ↓reduceIte, pow_zero, one_mul]
        have ht_nn : 0 ≤ (n : ℝ) * y := by positivity
        have hpoly : (1 + (n : ℝ) * y) ^ 3 ≤ 8 * (1 + ((n : ℝ) * y) ^ 3) := by
          nlinarith [sq_nonneg ((n : ℝ) * y - 1)]
        nlinarith [Real.exp_pos (-Real.pi * ((n : ℝ) * y) ^ 2)]
    have hs0' := summable_pow_mul_exp_sq 0 (by norm_num) hy0
    have hs3' := summable_pow_mul_exp_sq 3 (by norm_num) hy0
    exact ((hs0'.add hs3').mul_left 8).of_nonneg_of_le
      (fun n => by by_cases hn : n = 0 <;> simp [phi, hn]; positivity) hphi_le_max
  let L : ℝ := 1 + 2 * Real.log y⁻¹
  have hL1 : 1 ≤ L := by
    have : 0 ≤ Real.log y⁻¹ := Real.log_nonneg ((one_le_inv₀ hy0).mpr hy1)
    linarith
  have hyFoff_le : ∀ p : ℕ × ℕ, y * Foff p ≤ 32 * L * (phi p.1 * phi p.2) := by
    rintro ⟨m, n⟩
    by_cases hcond : 1 ≤ m ∧ 1 ≤ n ∧ ¬ IsSquare (oddPart (m * n))
    · rcases hcond with ⟨hm, hn, hnsq⟩
      have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      dsimp only [Foff]
      simp only [hm, hn, hnsq, not_false_eq_true, and_self, ↓reduceIte]
      rw [jacobiThetaPairSum_factor w j y D m n hm hn hy0.le]
      have hw_le : ‖w m * star (w n)‖ ≤ 1 := by
        rw [norm_mul, norm_star]
        calc ‖w m‖ * ‖w n‖ ≤ 1 * 1 := mul_le_mul (hw m) (hw n) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hJ_bd := jacobi_sum_mod_eight_bound m n X hm hn hr hnsq
      have hmy_pos : 0 < (m : ℝ) * y := by positivity
      have hny_pos : 0 < (n : ℝ) * y := by positivity
      have hsqrt_mn : y * Real.sqrt ((m : ℝ) * (n : ℝ)) =
          Real.sqrt ((m : ℝ) * y) * Real.sqrt ((n : ℝ) * y) := by
        calc
          y * Real.sqrt ((m : ℝ) * (n : ℝ))
              = Real.sqrt (y ^ 2) * Real.sqrt ((m : ℝ) * (n : ℝ)) := by rw [Real.sqrt_sq hy0.le]
          _ = Real.sqrt (y ^ 2 * ((m : ℝ) * (n : ℝ))) := (Real.sqrt_mul (sq_nonneg y) _).symm
          _ = Real.sqrt (((m : ℝ) * y) * ((n : ℝ) * y)) := by congr 1; ring
          _ = Real.sqrt ((m : ℝ) * y) * Real.sqrt ((n : ℝ) * y) := Real.sqrt_mul hmy_pos.le _
      have hlog_bd : 1 + Real.log ((m : ℝ) * (n : ℝ)) ≤
          L * (1 + (m : ℝ) * y) * (1 + (n : ℝ) * y) := by
        have hmn_eq : (m : ℝ) * (n : ℝ) = ((m : ℝ) * y) * ((n : ℝ) * y) * y⁻¹ ^ 2 := by
          field_simp [hy0.ne']
        rw [hmn_eq, Real.log_mul (by positivity) (by positivity),
          Real.log_mul hmy_pos.ne' hny_pos.ne', Real.log_pow]
        have hlm := Real.log_le_sub_one_of_pos hmy_pos
        have hln := Real.log_le_sub_one_of_pos hny_pos
        have h1 : 1 + (Real.log ((m : ℝ) * y) + Real.log ((n : ℝ) * y) +
            (2 : ℕ) * Real.log y⁻¹) ≤ L + (m : ℝ) * y + (n : ℝ) * y := by
          push_cast; dsimp only [L]; linarith
        have h2 : L + (m : ℝ) * y + (n : ℝ) * y ≤ L * (1 + (m : ℝ) * y) * (1 + (n : ℝ) * y) := by
          calc L + (m : ℝ) * y + (n : ℝ) * y
              ≤ L + L * ((m : ℝ) * y) + L * ((n : ℝ) * y) + L * ((m : ℝ) * y * ((n : ℝ) * y)) := by
                have hmy_L : (m : ℝ) * y ≤ L * ((m : ℝ) * y) := le_mul_of_one_le_left hmy_pos.le hL1
                have hny_L : (n : ℝ) * y ≤ L * ((n : ℝ) * y) := le_mul_of_one_le_left hny_pos.le hL1
                have hprod_nn : 0 ≤ L * ((m : ℝ) * y * ((n : ℝ) * y)) := by
                  have hL_nn : 0 ≤ L := zero_le_one.trans hL1
                  positivity
                linarith
            _ = L * (1 + (m : ℝ) * y) * (1 + (n : ℝ) * y) := by ring
        exact h1.trans h2
      have h_pow_m : Real.sqrt ((m : ℝ) * y) * ((m : ℝ) * y) ^ j * (1 + (m : ℝ) * y) ≤
          (1 + (m : ℝ) * y) ^ 3 := by
        have hs_le : Real.sqrt ((m : ℝ) * y) ≤ 1 + (m : ℝ) * y := by
          by_cases hm1 : (m : ℝ) * y ≤ 1
          · exact (Real.sqrt_le_one.mpr hm1).trans (by linarith [hmy_pos.le])
          · push Not at hm1
            have hsq : Real.sqrt ((m : ℝ) * y) ≤ (m : ℝ) * y :=
              Real.sqrt_le_iff.mpr ⟨hmy_pos.le, by nlinarith⟩
            linarith
        have hj_le : ((m : ℝ) * y) ^ j ≤ 1 + (m : ℝ) * y := by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp; linarith
        calc
          Real.sqrt ((m : ℝ) * y) * ((m : ℝ) * y) ^ j * (1 + (m : ℝ) * y)
              ≤ (1 + (m : ℝ) * y) * (1 + (m : ℝ) * y) * (1 + (m : ℝ) * y) := by gcongr
          _ = (1 + (m : ℝ) * y) ^ 3 := by ring
      have h_pow_n : Real.sqrt ((n : ℝ) * y) * ((n : ℝ) * y) ^ j * (1 + (n : ℝ) * y) ≤
          (1 + (n : ℝ) * y) ^ 3 := by
        have hs_le : Real.sqrt ((n : ℝ) * y) ≤ 1 + (n : ℝ) * y := by
          by_cases hn1 : (n : ℝ) * y ≤ 1
          · exact (Real.sqrt_le_one.mpr hn1).trans (by linarith [hny_pos.le])
          · push Not at hn1
            have hsq : Real.sqrt ((n : ℝ) * y) ≤ (n : ℝ) * y :=
              Real.sqrt_le_iff.mpr ⟨hny_pos.le, by nlinarith⟩
            linarith
        have hj_le : ((n : ℝ) * y) ^ j ≤ 1 + (n : ℝ) * y := by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp; linarith
        calc
          Real.sqrt ((n : ℝ) * y) * ((n : ℝ) * y) ^ j * (1 + (n : ℝ) * y)
              ≤ (1 + (n : ℝ) * y) * (1 + (n : ℝ) * y) * (1 + (n : ℝ) * y) := by gcongr
          _ = (1 + (n : ℝ) * y) ^ 3 := by ring
      have h_sum_nn : 0 ≤ ‖∑ d ∈ D, ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖ :=
        norm_nonneg _
      have h_J_bd' :
          ‖∑ d ∈ D, ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖ ≤
            32 * Real.sqrt ((m : ℝ) * (n : ℝ)) * (1 + Real.log ((m : ℝ) * (n : ℝ))) := by
        rw [hD]; exact hJ_bd
      calc
        y * (‖w m * star (w n)‖ * ((m : ℝ) * y) ^ j * ((n : ℝ) * y) ^ j *
            Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2) * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) *
            ‖∑ d ∈ D, ((jacobiSym (m : ℤ) d * jacobiSym (n : ℤ) d : ℤ) : ℂ)‖)
            ≤ y * (1 * ((m : ℝ) * y) ^ j * ((n : ℝ) * y) ^ j *
                Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2) * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) *
                (32 * Real.sqrt ((m : ℝ) * (n : ℝ)) * (1 + Real.log ((m : ℝ) * (n : ℝ))))) := by
              gcongr
        _ = 32 * (y * Real.sqrt ((m : ℝ) * (n : ℝ))) * (1 + Real.log ((m : ℝ) * (n : ℝ))) *
              (((m : ℝ) * y) ^ j * Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2)) *
              (((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) := by ring
        _ ≤ 32 * (Real.sqrt ((m : ℝ) * y) * Real.sqrt ((n : ℝ) * y)) *
              (L * (1 + (m : ℝ) * y) * (1 + (n : ℝ) * y)) *
              (((m : ℝ) * y) ^ j * Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2)) *
              (((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) := by
              rw [hsqrt_mn]; gcongr
        _ = 32 * L *
              (Real.sqrt ((m : ℝ) * y) * ((m : ℝ) * y) ^ j * (1 + (m : ℝ) * y) *
                Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2)) *
              (Real.sqrt ((n : ℝ) * y) * ((n : ℝ) * y) ^ j * (1 + (n : ℝ) * y) *
                Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) := by ring
        _ ≤ 32 * L * ((1 + (m : ℝ) * y) ^ 3 * Real.exp (-Real.pi * ((m : ℝ) * y) ^ 2)) *
              ((1 + (n : ℝ) * y) ^ 3 * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) := by gcongr
        _ = 32 * L * (phi m * phi n) := by simp only [phi, hm0, hn0, ↓reduceIte]; ring
    · simp only [Foff, hcond, ↓reduceIte, mul_zero]
      have hphi_nn : ∀ k : ℕ, 0 ≤ phi k := fun k => by
        by_cases hk : k = 0
        · simp [phi, hk]
        · simp [phi, hk]; positivity
      exact mul_nonneg (by positivity) (mul_nonneg (hphi_nn m) (hphi_nn n))
  have hphi_prod_sum : Summable fun p : ℕ × ℕ => phi p.1 * phi p.2 :=
    summable_mul_of_summable_norm
      (hphi_sum.congr fun n => (Real.norm_of_nonneg (by by_cases hn : n = 0 <;> simp [phi, hn]; positivity)).symm)
      (hphi_sum.congr fun n => (Real.norm_of_nonneg (by by_cases hn : n = 0 <;> simp [phi, hn]; positivity)).symm)
  calc
    y * ∑' p : ℕ × ℕ, Foff p = ∑' p : ℕ × ℕ, y * Foff p := by rw [tsum_mul_left]
    _ ≤ ∑' p : ℕ × ℕ, 32 * L * (phi p.1 * phi p.2) :=
          (hFoff_sum.mul_left y).tsum_le_tsum hyFoff_le (hphi_prod_sum.mul_left (32 * L))
    _ = 32 * L * ∑' p : ℕ × ℕ, phi p.1 * phi p.2 := by rw [tsum_mul_left]
    _ = 32 * L * ((∑' m : ℕ, phi m) * (∑' n : ℕ, phi n)) := by
          congr 1
          exact (tsum_mul_tsum_of_summable_norm
            (hphi_sum.congr fun n => (Real.norm_of_nonneg (by by_cases hn : n = 0 <;> simp [phi, hn]; positivity)).symm)
            (hphi_sum.congr fun n => (Real.norm_of_nonneg (by by_cases hn : n = 0 <;> simp [phi, hn]; positivity)).symm)).symm
    _ ≤ 32 * L * ((24 * y⁻¹) * (24 * y⁻¹)) := by
          have hphi_tsum_nn : 0 ≤ ∑' n : ℕ, phi n :=
            tsum_nonneg fun n => by
              by_cases hn : n = 0
              · simp [phi, hn]
              · simp [phi, hn]; positivity
          gcongr
    _ = 18432 * y⁻¹ ^ 2 * L := by ring
    _ ≤ 65536 * y⁻¹ ^ 2 * (1 + Real.log y⁻¹) := by
          have hlog_nn : 0 ≤ Real.log y⁻¹ := Real.log_nonneg ((one_le_inv₀ hy0).mpr hy1)
          have hL_bd : L ≤ 2 * (1 + Real.log y⁻¹) := by dsimp only [L]; linarith
          calc
            18432 * y⁻¹ ^ 2 * L ≤ 18432 * y⁻¹ ^ 2 * (2 * (1 + Real.log y⁻¹)) := by gcongr
            _ = 36864 * y⁻¹ ^ 2 * (1 + Real.log y⁻¹) := by ring
            _ ≤ 65536 * y⁻¹ ^ 2 * (1 + Real.log y⁻¹) := by gcongr; norm_num

private lemma liuTheta_jacobi_norm_sq_eq (w : ℕ → ℂ) (j : ℕ)
    {y : ℝ} (hy0 : 0 < y) (d : ℕ)
    (hterm_sum : Summable (fun n => ‖jacobiThetaTerm w j y d n‖))
    (hstar_term_sum : Summable (fun n => ‖star (jacobiThetaTerm w j y d n)‖)) :
    ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j y‖ ^ 2 =
      y * (∑' p : ℕ × ℕ, jacobiThetaTerm w j y d p.1 * star (jacobiThetaTerm w j y d p.2)).re := by
  have hliu : liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j y =
      (y : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℕ, jacobiThetaTerm w j y d n := by
    unfold liuTheta
    simp only [hy0, ↓reduceIte]
    congr 1
  have hy_norm : ‖(y : ℂ) ^ (1 / 2 : ℂ)‖ ^ 2 = y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hy0.le]
  have hprod_tsum :
      (∑' m : ℕ, jacobiThetaTerm w j y d m) * star (∑' n : ℕ, jacobiThetaTerm w j y d n) =
        ∑' p : ℕ × ℕ, jacobiThetaTerm w j y d p.1 * star (jacobiThetaTerm w j y d p.2) := by
    have hstar_sum : star (∑' n : ℕ, jacobiThetaTerm w j y d n) =
        ∑' n : ℕ, star (jacobiThetaTerm w j y d n) :=
      ((hterm_sum.of_norm).hasSum.star.tsum_eq).symm
    rw [hstar_sum]
    exact tsum_mul_tsum_of_summable_norm hterm_sum hstar_term_sum
  have hsq_re : ‖∑' n : ℕ, jacobiThetaTerm w j y d n‖ ^ 2 =
      (∑' p : ℕ × ℕ, jacobiThetaTerm w j y d p.1 * star (jacobiThetaTerm w j y d p.2)).re := by
    rw [← Complex.normSq_eq_norm_sq]
    have hm : (∑' n : ℕ, jacobiThetaTerm w j y d n) * star (∑' n : ℕ, jacobiThetaTerm w j y d n) =
        (Complex.normSq (∑' n : ℕ, jacobiThetaTerm w j y d n) : ℂ) := by
      simpa [RCLike.star_def] using Complex.mul_conj (∑' n : ℕ, jacobiThetaTerm w j y d n)
    rw [hprod_tsum] at hm
    have hre := congrArg Complex.re hm
    simpa using hre.symm
  rw [hliu, norm_mul, mul_pow, hy_norm, hsq_re]

private lemma jacobiThetaTerm_summable_norm (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    {j : ℕ} (hj : j ≤ 1) {y : ℝ} (hy0 : 0 < y) (d : ℕ) :
    Summable (fun n => ‖jacobiThetaTerm w j y d n‖) := by
  refine (summable_liuTheta_norm_of_le (a := fun n => w n * (jacobiSym (n : ℤ) d : ℂ))
    (fun n => ?_) hj hy0).congr fun n => ?_
  · rw [norm_mul, Complex.norm_intCast]
    have hj1 : |jacobiSym (n : ℤ) d| ≤ 1 := by
      rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
    have hjr : |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 := by exact_mod_cast hj1
    calc ‖w n‖ * |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 * 1 := mul_le_mul (hw n) hjr (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · by_cases hn : n = 0 <;> simp [jacobiThetaTerm, hn, mul_assoc]

private lemma generic_pairSum_summable (D : Finset ℕ) (g : ℕ → ℕ → ℂ)
    (hg : ∀ d, Summable (fun n => ‖g d n‖)) :
    Summable (fun p : ℕ × ℕ => ‖∑ d ∈ D, g d p.1 * star (g d p.2)‖) := by
  have hd_norm : ∀ d : ℕ, Summable fun n => ‖‖g d n‖‖ := fun d =>
    (hg d).congr fun n => (Real.norm_of_nonneg (norm_nonneg _)).symm
  have hd_prod : ∀ d : ℕ, Summable fun p : ℕ × ℕ => ‖g d p.1‖ * ‖g d p.2‖ := fun d =>
    summable_mul_of_summable_norm (hd_norm d) (hd_norm d)
  have h_dom : Summable fun p : ℕ × ℕ => ∑ d ∈ D, ‖g d p.1‖ * ‖g d p.2‖ := by
    induction D using Finset.induction_on with
    | empty => simp [summable_zero]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hd_prod a).add ih
  refine h_dom.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul, norm_star]

private lemma generic_pairSum_outer_le (D : Finset ℕ) (g : ℕ → ℕ → ℂ)
    (hg : ∀ d, Summable (fun n => ‖g d n‖)) :
    (∑ d ∈ D, (∑' p : ℕ × ℕ, g d p.1 * star (g d p.2)).re) ≤
      ∑' p : ℕ × ℕ, ‖∑ d ∈ D, g d p.1 * star (g d p.2)‖ := by
  have hd_norm : ∀ d : ℕ, Summable fun n => ‖‖g d n‖‖ := fun d =>
    (hg d).congr fun n => (Real.norm_of_nonneg (norm_nonneg _)).symm
  have hpair : ∀ d : ℕ, Summable fun p : ℕ × ℕ => g d p.1 * star (g d p.2) := fun d =>
    ((summable_mul_of_summable_norm (hd_norm d) (hd_norm d)).congr fun p => by
      rw [norm_mul, norm_star]).of_norm
  have h1 : (∑ d ∈ D, (∑' p : ℕ × ℕ, g d p.1 * star (g d p.2)).re) =
      (∑ d ∈ D, ∑' p : ℕ × ℕ, g d p.1 * star (g d p.2)).re :=
    (Complex.re_sum D _).symm
  have h2 : (∑ d ∈ D, ∑' p : ℕ × ℕ, g d p.1 * star (g d p.2)) =
      ∑' p : ℕ × ℕ, ∑ d ∈ D, g d p.1 * star (g d p.2) :=
    (Summable.tsum_finsetSum (fun d _ => hpair d)).symm
  rw [h1, h2]
  exact (Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm (generic_pairSum_summable D g hg))

private lemma jacobiThetaPairSum_summable (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    {j : ℕ} (hj : j ≤ 1) (D : Finset ℕ) {y : ℝ} (hy0 : 0 < y) :
    Summable (jacobiThetaPairSum w j y D) :=
  generic_pairSum_summable D (jacobiThetaTerm w j y) (jacobiThetaTerm_summable_norm w hw hj hy0)

private lemma jacobiThetaPairSum_outer_le (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    {j : ℕ} (hj : j ≤ 1) (D : Finset ℕ) {y : ℝ} (hy0 : 0 < y) :
    ∑ d ∈ D, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j y‖ ^ 2 ≤
      y * ∑' p : ℕ × ℕ, jacobiThetaPairSum w j y D p := by
  have hterm_sum : ∀ d : ℕ, Summable (fun n => ‖jacobiThetaTerm w j y d n‖) :=
    jacobiThetaTerm_summable_norm w hw hj hy0
  have hstar_term_sum : ∀ d : ℕ, Summable (fun n => ‖star (jacobiThetaTerm w j y d n)‖) := fun d =>
    (hterm_sum d).congr fun n => (norm_star (jacobiThetaTerm w j y d n)).symm
  have h_ns : ∀ d : ℕ, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j y‖ ^ 2 =
      y * (∑' p : ℕ × ℕ, jacobiThetaTerm w j y d p.1 * star (jacobiThetaTerm w j y d p.2)).re :=
    fun d => liuTheta_jacobi_norm_sq_eq w j hy0 d (hterm_sum d) (hstar_term_sum d)
  have hsum_lhs :
      ∑ d ∈ D, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j y‖ ^ 2 =
        y * ∑ d ∈ D, (∑' p : ℕ × ℕ,
          jacobiThetaTerm w j y d p.1 * star (jacobiThetaTerm w j y d p.2)).re := by
    rw [Finset.sum_congr rfl fun d _ => h_ns d, ← Finset.mul_sum]
  rw [hsum_lhs]
  exact mul_le_mul_of_nonneg_left
    (generic_pairSum_outer_le D (jacobiThetaTerm w j y) hterm_sum) hy0.le

private lemma jacobiThetaPairSum_split (w : ℕ → ℂ) (j : ℕ) (y : ℝ) (D : Finset ℕ)
    (hF_sum : Summable (jacobiThetaPairSum w j y D)) :
    Summable (fun p : ℕ × ℕ =>
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ IsSquare (oddPart (p.1 * p.2)) then
        jacobiThetaPairSum w j y D p else 0) ∧
      (∑' p : ℕ × ℕ, jacobiThetaPairSum w j y D p) =
        (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSquare (oddPart (p.1 * p.2)) then
          jacobiThetaPairSum w j y D p else 0) +
        (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ IsSquare (oddPart (p.1 * p.2)) then
          jacobiThetaPairSum w j y D p else 0) := by
  have hF_nn : ∀ p : ℕ × ℕ, 0 ≤ jacobiThetaPairSum w j y D p := fun _ => norm_nonneg _
  have hFdiag_sum : Summable (fun p : ℕ × ℕ =>
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSquare (oddPart (p.1 * p.2)) then
        jacobiThetaPairSum w j y D p else 0) :=
    hF_sum.of_nonneg_of_le
      (fun p => by split_ifs; exacts [hF_nn p, le_rfl])
      (fun p => by split_ifs; exacts [le_rfl, hF_nn p])
  have hFoff_sum : Summable (fun p : ℕ × ℕ =>
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ IsSquare (oddPart (p.1 * p.2)) then
        jacobiThetaPairSum w j y D p else 0) :=
    hF_sum.of_nonneg_of_le
      (fun p => by split_ifs; exacts [hF_nn p, le_rfl])
      (fun p => by split_ifs; exacts [le_rfl, hF_nn p])
  refine ⟨hFoff_sum, ?_⟩
  have h_pt : ∀ p : ℕ × ℕ, jacobiThetaPairSum w j y D p =
      (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSquare (oddPart (p.1 * p.2)) then
        jacobiThetaPairSum w j y D p else 0) +
      (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ IsSquare (oddPart (p.1 * p.2)) then
        jacobiThetaPairSum w j y D p else 0) := by
    intro p
    by_cases hp1 : 1 ≤ p.1 <;> by_cases hp2 : 1 ≤ p.2
    · by_cases hsq : IsSquare (oddPart (p.1 * p.2)) <;> simp [hp1, hp2, hsq]
    · have hp0 : p.2 = 0 := by omega
      simp [jacobiThetaPairSum, jacobiThetaTerm, hp0]
    · have hp0 : p.1 = 0 := by omega
      simp [jacobiThetaPairSum, jacobiThetaTerm, hp0]
    · have hp0 : p.1 = 0 := by omega
      simp [jacobiThetaPairSum, jacobiThetaTerm, hp0]
  rw [tsum_congr h_pt, hFdiag_sum.tsum_add hFoff_sum]

theorem sum_sq_jacobiTheta_le (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    {r : ℕ} (hr : r ∈ ({1, 3, 5, 7} : Finset ℕ)) (X : ℕ) (_hX : 1 ≤ X)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d % 8 = r),
        ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j y‖ ^ 2 ≤
      272 * (X : ℝ) * (1 + Real.log y⁻¹) + 65536 * y⁻¹ ^ 2 * (1 + Real.log y⁻¹) := by
  set D : Finset ℕ := (Finset.Icc 1 X).filter (fun d => d % 8 = r) with hD
  have hF_sum := jacobiThetaPairSum_summable w hw hj D hy0
  have h_outer := jacobiThetaPairSum_outer_le w hw hj D hy0
  obtain ⟨hFoff_sum, h_split⟩ := jacobiThetaPairSum_split w j y D hF_sum
  have hDX : D.card ≤ X := by
    rw [hD]
    exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have h_diag_bound := jacobiThetaPairSum_diag_le w hw hj D X hDX hy0 hy1 hF_sum
  have h_off_bound := jacobiThetaPairSum_off_le w hw hj hr D X hD hy0 hy1 hFoff_sum
  calc
    ∑ d ∈ D, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j y‖ ^ 2
        ≤ y * ∑' p : ℕ × ℕ, jacobiThetaPairSum w j y D p := h_outer
    _ = y * ∑' p : ℕ × ℕ, (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ IsSquare (oddPart (p.1 * p.2)) then
            jacobiThetaPairSum w j y D p else 0) +
          y * ∑' p : ℕ × ℕ, (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ IsSquare (oddPart (p.1 * p.2)) then
            jacobiThetaPairSum w j y D p else 0) := by rw [h_split, mul_add]
    _ ≤ 272 * (X : ℝ) * (1 + Real.log y⁻¹) + 65536 * y⁻¹ ^ 2 * (1 + Real.log y⁻¹) :=
          add_le_add h_diag_bound h_off_bound

lemma primTwist_natCast_eq_jacobi {q0 d : ℕ} [NeZero q0] [Fact d.Prime]
    (_hd2 : d ≠ 2) (_hcop : Nat.Coprime d q0) (χ : DirichletCharacter ℂ q0) (n : ℕ) :
    letI : NeZero (χ.conductor * d) :=
      ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
    primTwist q0 d χ (n : ZMod (χ.conductor * d)) =
      χ.primitiveCharacter (n : ZMod χ.conductor) * (jacobiSym (n : ℤ) d : ℂ) := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have : NeZero (χ.conductor * d) :=
    ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
  have hd : d.Prime := Fact.out
  by_cases hcop_n : Nat.Coprime n (χ.conductor * d)
  · have hcop_z : IsCoprime (n : ℤ) ((χ.conductor * d : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_n
    unfold primTwist
    rw [show (n : ZMod (χ.conductor * d)) = ((n : ℤ) : ZMod (χ.conductor * d)) by push_cast; rfl,
      MulChar.mul_apply,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop_z,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop_z]
    push_cast
    congr 1
    rw [show (n : ZMod d) = ((n : ℤ) : ZMod d) by push_cast; rfl,
      legendreDirichletChar_apply_int, jacobiSym.legendreSym.to_jacobiSym]
  · have hnu : ¬ IsUnit (n : ZMod (χ.conductor * d)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hnu]
    by_cases hnc : Nat.Coprime n χ.conductor
    · have hnd : ¬ Nat.Coprime n d := fun h => hcop_n (hnc.mul_right h)
      have hg : ((n : ℤ)).gcd (d : ℤ) ≠ 1 := fun h1 => hnd h1
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr hg, Int.cast_zero, mul_zero]
    · have hnuc : ¬ IsUnit (n : ZMod χ.conductor) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hnuc, zero_mul]

lemma primTwist_parity_of_mod_eight {q0 : ℕ} [NeZero q0] (χ : DirichletCharacter ℂ q0)
    {r : ℕ} (hr : r ∈ ({1, 3, 5, 7} : Finset ℕ)) :
    ∃ j0 ≤ 1, ∀ (d : ℕ) [Fact d.Prime], d % 8 = r → d ≠ 2 → Nat.Coprime d q0 →
      letI : NeZero (χ.conductor * d) :=
        ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
      (if (primTwist q0 d χ).Even then 0 else 1) = j0 := by
  have hr_eq : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hr
  have hparity_d : ∀ (d : ℕ) [Fact d.Prime], d % 8 = r → d ≠ 2 → Nat.Coprime d q0 →
      (letI : NeZero (χ.conductor * d) :=
        ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
       (primTwist q0 d χ) (-1 : ZMod (χ.conductor * d)) =
         χ (-1 : ZMod q0) * (if r = 3 ∨ r = 7 then (-1 : ℂ) else 1)) := by
    intro d _ hd8 hd2 hcop
    have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
    have : NeZero (χ.conductor * d) :=
      ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
    unfold primTwist
    rw [show (-1 : ZMod (χ.conductor * d)) = ((-1 : ℤ) : ZMod (χ.conductor * d)) by push_cast; rfl,
      MulChar.mul_apply,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ isCoprime_one_left.neg_left,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ isCoprime_one_left.neg_left]
    have h1 : χ.primitiveCharacter ((-1 : ℤ) : ZMod χ.conductor) = χ (-1 : ZMod q0) := by
      have := congrArg (fun φ : DirichletCharacter ℂ q0 => φ (-1 : ZMod q0))
        (DirichletCharacter.changeLevel_primitiveCharacter χ)
      rw [show (-1 : ZMod q0) = ((-1 : ℤ) : ZMod q0) by push_cast; rfl,
        DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ isCoprime_one_left.neg_left] at this
      simpa using this
    have hleg : legendreDirichletChar d ((-1 : ℤ) : ZMod d) =
        if r = 3 ∨ r = 7 then (-1 : ℂ) else 1 := by
      have hd_odd : Odd d := Nat.odd_iff.mpr (by rcases hr_eq with rfl | rfl | rfl | rfl <;> omega)
      rw [legendreDirichletChar_apply_int, jacobiSym.legendreSym.to_jacobiSym,
        jacobiSym.at_neg_one hd_odd, ZMod.χ₄_nat_eq_if_mod_four]
      have hd_odd_mod : d % 2 = 1 := Nat.odd_iff.mp hd_odd
      rcases hr_eq with rfl | rfl | rfl | rfl
      · have : d % 4 = 1 := by omega
        simp [hd_odd_mod, this]
      · have : d % 4 = 3 := by omega
        simp [hd_odd_mod, this]
      · have : d % 4 = 1 := by omega
        simp [hd_odd_mod, this]
      · have : d % 4 = 3 := by omega
        simp [hd_odd_mod, this]
    rw [h1, hleg]
  let val : ℂ := χ (-1 : ZMod q0) * (if r = 3 ∨ r = 7 then (-1 : ℂ) else 1)
  have hval : val = 1 ∨ val = -1 := by
    dsimp only [val]
    rcases χ.even_or_odd with hE | hO
    · have hE' : χ (-1 : ZMod q0) = 1 := hE
      rw [hE', one_mul]
      split_ifs <;> simp
    · have hO' : χ (-1 : ZMod q0) = -1 := hO
      rw [hO']
      split_ifs <;> [left; right] <;> ring
  rcases hval with hv | hv
  · refine ⟨0, by norm_num, fun d _ hd8 hd2 hcop => ?_⟩
    have : NeZero (χ.conductor * d) :=
      ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
    have hev : (primTwist q0 d χ).Even := by
      rw [DirichletCharacter.Even, hparity_d d hd8 hd2 hcop]
      exact hv
    simp [hev]
  · refine ⟨1, le_rfl, fun d _ hd8 hd2 hcop => ?_⟩
    have : NeZero (χ.conductor * d) :=
      ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
    have hodd : (primTwist q0 d χ).Odd := by
      rw [DirichletCharacter.Odd, hparity_d d hd8 hd2 hcop]
      exact hv
    simp [hodd.not_even]

lemma integrableOn_liuTheta_mul_inv_Ioi_one {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {j : ℕ} (hj : j ≤ 1) :
    IntegrableOn (fun y : ℝ => ‖liuTheta a j y‖ * y⁻¹) (Set.Ioi (1 : ℝ)) := by
  have h_rpow : IntegrableOn (fun y : ℝ => (8 : ℝ) * y ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul 8
  refine h_rpow.mono' ?_ ?_
  · have hm : ContinuousOn (fun y : ℝ => ‖liuTheta a j y‖ * y⁻¹) (Set.Ioi (1 : ℝ)) := by
      refine ((continuousOn_liuTheta ha hj).mono (Set.Ioi_subset_Ioi zero_le_one)).norm.mul ?_
      exact continuousOn_inv₀.mono fun y hy => (lt_trans zero_lt_one (Set.mem_Ioi.mp hy)).ne'
    exact hm.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : 1 ≤ y := (Set.mem_Ioi.mp hy).le
    have hy0 : 0 < y := by linarith
    have hdec := liuTheta_pos_re_decay ha hj hy1
    have hexp_ge : (Real.pi * y ^ 2 / 2) ^ 2 / 4 ≤ Real.exp (Real.pi * y ^ 2 / 2) := by
      have t_nn : 0 ≤ Real.pi * y ^ 2 / 4 := by positivity
      have h1 : 1 + Real.pi * y ^ 2 / 4 ≤ Real.exp (Real.pi * y ^ 2 / 4) := by
        linarith [Real.add_one_le_exp (Real.pi * y ^ 2 / 4)]
      have h2 : (1 + Real.pi * y ^ 2 / 4) ^ 2 ≤ (Real.exp (Real.pi * y ^ 2 / 4)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (Real.pi * y ^ 2 / 2) ^ 2 / 4 ≤ (1 + Real.pi * y ^ 2 / 4) ^ 2 := by
        nlinarith [sq_nonneg (Real.pi * y ^ 2 / 4)]
      rw [← Real.exp_nat_mul] at h2
      have heq : (2 : ℕ) * (Real.pi * y ^ 2 / 4) = Real.pi * y ^ 2 / 2 := by ring
      rw [heq] at h2
      linarith
    have hy4_le : y ^ 4 / 2 ≤ Real.exp (Real.pi * y ^ 2 / 2) := by
      have h1 : y ^ 4 / 2 ≤ (Real.pi * y ^ 2 / 2) ^ 2 / 4 := by
        have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
        nlinarith [sq_nonneg (y ^ 2)]
      linarith
    have hexp_inv : Real.exp (-Real.pi * y ^ 2 / 2) ≤ 2 * y ^ (-4 : ℝ) := by
      rw [show -Real.pi * y ^ 2 / 2 = -(Real.pi * y ^ 2 / 2) by ring, Real.exp_neg]
      have hy4_pos : 0 < y ^ 4 / 2 := by positivity
      have hinv := inv_anti₀ hy4_pos hy4_le
      calc
        (Real.exp (Real.pi * y ^ 2 / 2))⁻¹ ≤ (y ^ 4 / 2)⁻¹ := hinv
        _ = 2 * y ^ (-4 : ℝ) := by
              rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
              ring
    have hpow : y ^ (3 / 2 : ℝ) * y⁻¹ * y ^ (-4 : ℝ) ≤ y ^ (-2 : ℝ) := by
      have h1 : y ^ (3 / 2 : ℝ) * y⁻¹ * y ^ (-4 : ℝ) = y ^ (-7 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one y, ← Real.rpow_add hy0, ← Real.rpow_add hy0]
        congr 1; norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      ‖liuTheta a j y‖ * y⁻¹ ≤ (4 * y ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * y ^ 2 / 2)) * y⁻¹ :=
        mul_le_mul_of_nonneg_right hdec (inv_nonneg.mpr hy0.le)
      _ ≤ (4 * y ^ (3 / 2 : ℝ) * (2 * y ^ (-4 : ℝ))) * y⁻¹ := by gcongr
      _ = 8 * (y ^ (3 / 2 : ℝ) * y⁻¹ * y ^ (-4 : ℝ)) := by ring
      _ ≤ 8 * y ^ (-2 : ℝ) := by gcongr

lemma integral_liuTheta_Ioi_one_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {j : ℕ} (hj : j ≤ 1) :
    ∫ y in Set.Ioi (1 : ℝ), ‖liuTheta a j y‖ * y⁻¹ ≤ 8 := by
  have h_rpow_eq : ∫ y in Set.Ioi (1 : ℝ), (8 : ℝ) * y ^ (-2 : ℝ) = 8 := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos]
    norm_num
  have h_rpow_int : IntegrableOn (fun y : ℝ => (8 : ℝ) * y ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul 8
  have h_int := integrableOn_liuTheta_mul_inv_Ioi_one ha hj
  calc
    ∫ y in Set.Ioi (1 : ℝ), ‖liuTheta a j y‖ * y⁻¹
        ≤ ∫ y in Set.Ioi (1 : ℝ), (8 : ℝ) * y ^ (-2 : ℝ) := by
          refine MeasureTheory.setIntegral_mono_on h_int h_rpow_int measurableSet_Ioi fun y hy => ?_
          have hy1 : 1 ≤ y := (Set.mem_Ioi.mp hy).le
          have hy0 : 0 < y := by linarith
          have hdec := liuTheta_pos_re_decay ha hj hy1
          have hexp_ge : y ^ 4 / 2 ≤ Real.exp (Real.pi * y ^ 2 / 2) := by
            have h1 : 1 + Real.pi * y ^ 2 / 4 ≤ Real.exp (Real.pi * y ^ 2 / 4) := by
              linarith [Real.add_one_le_exp (Real.pi * y ^ 2 / 4)]
            have h2 : (1 + Real.pi * y ^ 2 / 4) ^ 2 ≤ (Real.exp (Real.pi * y ^ 2 / 4)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            rw [← Real.exp_nat_mul] at h2
            have heq : (2 : ℕ) * (Real.pi * y ^ 2 / 4) = Real.pi * y ^ 2 / 2 := by ring
            rw [heq] at h2
            have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have h4 : y ^ 4 / 2 ≤ (1 + Real.pi * y ^ 2 / 4) ^ 2 := by
              have : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
              nlinarith [sq_nonneg (y ^ 2)]
            linarith
          have hexp_inv : Real.exp (-Real.pi * y ^ 2 / 2) ≤ 2 * y ^ (-4 : ℝ) := by
            rw [show -Real.pi * y ^ 2 / 2 = -(Real.pi * y ^ 2 / 2) by ring, Real.exp_neg]
            calc
              (Real.exp (Real.pi * y ^ 2 / 2))⁻¹ ≤ (y ^ 4 / 2)⁻¹ := inv_anti₀ (by positivity) hexp_ge
              _ = 2 * y ^ (-4 : ℝ) := by
                    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
                    ring
          have hpow : y ^ (3 / 2 : ℝ) * y⁻¹ * y ^ (-4 : ℝ) ≤ y ^ (-2 : ℝ) := by
            rw [show y ^ (3 / 2 : ℝ) * y⁻¹ * y ^ (-4 : ℝ) = y ^ (-7 / 2 : ℝ) by
              rw [← Real.rpow_neg_one y, ← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 1; norm_num]
            exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
          calc
            ‖liuTheta a j y‖ * y⁻¹ ≤ (4 * y ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * y ^ 2 / 2)) * y⁻¹ :=
              mul_le_mul_of_nonneg_right hdec (inv_nonneg.mpr hy0.le)
            _ ≤ (4 * y ^ (3 / 2 : ℝ) * (2 * y ^ (-4 : ℝ))) * y⁻¹ := by gcongr
            _ = 8 * (y ^ (3 / 2 : ℝ) * y⁻¹ * y ^ (-4 : ℝ)) := by ring
            _ ≤ 8 * y ^ (-2 : ℝ) := by gcongr
    _ = 8 := h_rpow_eq

theorem sum_liuJ_primes_le {q0 : ℕ} [NeZero q0] (χ : DirichletCharacter ℂ q0)
    {r : ℕ} (hr : r ∈ ({1, 3, 5, 7} : Finset ℕ)) (X : ℕ) (hX : 1 ≤ X)
    {T_an : ℝ} (hT : 1 ≤ T_an) (S : Finset ℕ)
    (hS : ∀ d ∈ S, d ∈ Finset.Icc 1 X ∧ d.Prime ∧ d % 8 = r ∧ d ≠ 2 ∧ ¬ d ∣ q0) :
    ∑ d ∈ S, (if hd : d.Prime then
      let _ : Fact d.Prime := ⟨hd⟩
      let _ : NeZero (χ.conductor * d) :=
        ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hd.ne_zero⟩
      liuJ (χ.conductor * d) (primTwist q0 d χ) T_an else 0) ≤
      550 * (1 + Real.log T_an) * ((X : ℝ) * (1 + Real.log T_an) + Real.sqrt (X : ℝ) * T_an) := by
  have hT_pos : 0 < T_an := by linarith
  have hT_inv_pos : 0 < T_an⁻¹ := inv_pos.mpr hT_pos
  have hT_inv_le1 : T_an⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hlogT_nn : 0 ≤ Real.log T_an := Real.log_nonneg hT
  have hL_ge1 : 1 ≤ 1 + Real.log T_an := by linarith
  obtain ⟨j0, hj0, hj0_eq⟩ := primTwist_parity_of_mod_eight χ hr
  let w₁ : ℕ → ℂ := fun n => χ.primitiveCharacter (n : ZMod χ.conductor)
  let w₂ : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)
  have hw1 : ∀ n, ‖w₁ n‖ ≤ 1 := fun n => χ.primitiveCharacter.norm_le_one _
  have hw2 : ∀ n, ‖w₂ n‖ ≤ 1 := by
    intro n
    rw [norm_mul, Complex.norm_intCast]
    have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    calc
      |(ArithmeticFunction.moebius n : ℝ)| * ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖
          ≤ 1 * 1 := mul_le_mul hm (χ.primitiveCharacter.norm_le_one _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h_sum_term : ∀ (d : ℕ) (hd : d ∈ S),
      (if hdp : d.Prime then
        let _ : Fact d.Prime := ⟨hdp⟩
        let _ : NeZero (χ.conductor * d) :=
          ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hdp.ne_zero⟩
        liuJ (χ.conductor * d) (primTwist q0 d χ) T_an else 0) ≤
        (∫ y in Set.Ioc T_an⁻¹ 1,
          (‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ +
           ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖) * y⁻¹) + 16 := by
    intro d hd
    rcases hS d hd with ⟨_, hdP, hd8, hd2, hdq0⟩
    simp only [hdP, ↓reduceDIte]
    have : Fact d.Prime := ⟨hdP⟩
    have hcop : Nat.Coprime d q0 := hdP.coprime_iff_not_dvd.mpr hdq0
    have : NeZero (χ.conductor * d) :=
      ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hdP.ne_zero⟩
    let ψ := primTwist q0 d χ
    have hj_eq : (if ψ.Even then 0 else 1) = j0 := hj0_eq d hd8 hd2 hcop
    let f1 : ℝ → ℝ := fun y => ‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹
    let f2 : ℝ → ℝ := fun y => ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹
    have ha1_eq : ∀ y : ℝ, liuTheta (fun n => ψ n) j0 y =
        liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y := by
      intro y
      unfold liuTheta
      split_ifs <;> [congr 1; rfl]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        rw [primTwist_natCast_eq_jacobi hd2 hcop χ n]
    have ha2_eq : ∀ y : ℝ, liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) j0 y =
        liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y := by
      intro y
      unfold liuTheta
      split_ifs <;> [congr 1; rfl]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        rw [primTwist_natCast_eq_jacobi hd2 hcop χ n]
        simp only [w₂]; ring
    have hw1d : ∀ n, ‖w₁ n * (jacobiSym (n : ℤ) d : ℂ)‖ ≤ 1 := by
      intro n
      rw [norm_mul, Complex.norm_intCast]
      have hj1 : |jacobiSym (n : ℤ) d| ≤ 1 := by
        rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
      have hjr : |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 := by exact_mod_cast hj1
      calc
        ‖w₁ n‖ * |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 * 1 := mul_le_mul (hw1 n) hjr (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hw2d : ∀ n, ‖w₂ n * (jacobiSym (n : ℤ) d : ℂ)‖ ≤ 1 := by
      intro n
      rw [norm_mul, Complex.norm_intCast]
      have hj1 : |jacobiSym (n : ℤ) d| ≤ 1 := by
        rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
      have hjr : |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 := by exact_mod_cast hj1
      calc
        ‖w₂ n‖ * |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 * 1 := mul_le_mul (hw2 n) hjr (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hf1_ioc : IntegrableOn f1 (Set.Ioc T_an⁻¹ 1) := by
      have hcont : ContinuousOn f1 (Set.Icc T_an⁻¹ 1) := by
        have hsub : Set.Icc T_an⁻¹ 1 ⊆ Set.Ioi 0 := fun y hy =>
          Set.mem_Ioi.mpr (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1)
        exact ((continuousOn_liuTheta hw1d hj0).mono hsub).norm.mul
          (continuousOn_inv₀.mono fun y hy => (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hf2_ioc : IntegrableOn f2 (Set.Ioc T_an⁻¹ 1) := by
      have hcont : ContinuousOn f2 (Set.Icc T_an⁻¹ 1) := by
        have hsub : Set.Icc T_an⁻¹ 1 ⊆ Set.Ioi 0 := fun y hy =>
          Set.mem_Ioi.mpr (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1)
        exact ((continuousOn_liuTheta hw2d hj0).mono hsub).norm.mul
          (continuousOn_inv₀.mono fun y hy => (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hf1_ioi : IntegrableOn f1 (Set.Ioi 1) := integrableOn_liuTheta_mul_inv_Ioi_one hw1d hj0
    have hf2_ioi : IntegrableOn f2 (Set.Ioi 1) := integrableOn_liuTheta_mul_inv_Ioi_one hw2d hj0
    have hunion : Set.Ioi T_an⁻¹ = Set.Ioc T_an⁻¹ 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi hT_inv_le1).symm
    have hdisj : Disjoint (Set.Ioc T_an⁻¹ 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi le_rfl
    have hliuJ_eq : liuJ (χ.conductor * d) ψ T_an =
        ∫ y in Set.Ioi T_an⁻¹, (f1 + f2) y := by
      unfold liuJ
      dsimp only
      rw [hj_eq]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [ha1_eq, ha2_eq]
      dsimp only [Pi.add_apply, f1, f2]; ring
    rw [hliuJ_eq, hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hf1_ioc.add hf2_ioc) (hf1_ioi.add hf2_ioi)]
    have htail1 : ∫ y in Set.Ioi 1, f1 y ≤ 8 := integral_liuTheta_Ioi_one_le hw1d hj0
    have htail2 : ∫ y in Set.Ioi 1, f2 y ≤ 8 := integral_liuTheta_Ioi_one_le hw2d hj0
    have htail_sum : ∫ y in Set.Ioi 1, (f1 + f2) y ≤ 16 := by
      dsimp only [Pi.add_apply]
      rw [MeasureTheory.integral_add hf1_ioi hf2_ioi]
      linarith
    have hmain_eq : ∫ y in Set.Ioc T_an⁻¹ 1, (f1 + f2) y =
        ∫ y in Set.Ioc T_an⁻¹ 1,
          (‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ +
           ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖) * y⁻¹ := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
      dsimp only [Pi.add_apply, f1, f2]; ring
    linarith
  have hS_sub : S ⊆ (Finset.Icc 1 X).filter (fun d => d % 8 = r) := fun d hd =>
    Finset.mem_filter.mpr ⟨(hS d hd).1, (hS d hd).2.2.1⟩
  have hS_card : (S.card : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS_sub).trans
      ((Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc]))
  have hint_w : ∀ (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1),
      ∑ d ∈ S, ∫ y in Set.Ioc T_an⁻¹ 1,
        ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹ ≤
        17 * (X : ℝ) * (1 + Real.log T_an) ^ 2 + 256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * T_an := by
    intro w hw
    have hwd : ∀ d : ℕ, ∀ n : ℕ, ‖w n * (jacobiSym (n : ℤ) d : ℂ)‖ ≤ 1 := by
      intro d n
      rw [norm_mul, Complex.norm_intCast]
      have hj1 : |jacobiSym (n : ℤ) d| ≤ 1 := by
        rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
      have hjr : |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 := by exact_mod_cast hj1
      calc
        ‖w n‖ * |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 * 1 := mul_le_mul (hw n) hjr (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h_int_d : ∀ d ∈ S, IntegrableOn
        (fun y : ℝ => ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹)
        (Set.Ioc T_an⁻¹ 1) := by
      intro d _
      have hcont : ContinuousOn
          (fun y : ℝ => ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹)
          (Set.Icc T_an⁻¹ 1) := by
        have hsub : Set.Icc T_an⁻¹ 1 ⊆ Set.Ioi 0 := fun y hy =>
          Set.mem_Ioi.mpr (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1)
        exact ((continuousOn_liuTheta (hwd d) hj0).mono hsub).norm.mul
          (continuousOn_inv₀.mono fun y hy => (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h_rhs_int : IntegrableOn
        (fun y : ℝ => 17 * (X : ℝ) * (1 + Real.log T_an) * y⁻¹ +
          256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y ^ (-2 : ℝ))
        (Set.Ioc T_an⁻¹ 1) := by
      have h1 : ContinuousOn (fun y : ℝ => 17 * (X : ℝ) * (1 + Real.log T_an) * y⁻¹ +
          256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y ^ (-2 : ℝ)) (Set.Icc T_an⁻¹ 1) := by
        refine ContinuousOn.add ?_ ?_
        · exact continuousOn_const.mul (continuousOn_inv₀.mono fun y hy =>
            (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1).ne')
        · refine continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const fun y hy => ?_)
          exact Or.inl (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1).ne'
      exact h1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h_sum_int :
        ∑ d ∈ S, ∫ y in Set.Ioc T_an⁻¹ 1,
          ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹ =
        ∫ y in Set.Ioc T_an⁻¹ 1,
          ∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹ :=
      (MeasureTheory.integral_finsetSum S fun d hd => h_int_d d hd).symm
    have h_mono :
        ∫ y in Set.Ioc T_an⁻¹ 1,
          ∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹ ≤
        ∫ y in Set.Ioc T_an⁻¹ 1,
          (17 * (X : ℝ) * (1 + Real.log T_an) * y⁻¹ +
           256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y ^ (-2 : ℝ)) := by
      refine MeasureTheory.setIntegral_mono_on
        (integrable_finsetSum S fun d hd => h_int_d d hd) h_rhs_int measurableSet_Ioc fun y hy => ?_
      rcases Set.mem_Ioc.mp hy with ⟨hy_gt, hy_le1⟩
      have hy0 : 0 < y := lt_trans hT_inv_pos hy_gt
      have hyinv_le : y⁻¹ ≤ T_an := by
        rw [inv_le_comm₀ hy0 hT_pos]
        exact hy_gt.le
      have hlog_y : 1 + Real.log y⁻¹ ≤ 1 + Real.log T_an := by
        gcongr
      have hcs :
          (∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖) ^ 2 ≤
            (S.card : ℝ) * ∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hms := sum_sq_jacobiTheta_le w hw hj0 hr X hX hy0 hy_le1
      have hsum_sq_sub :
          ∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ ^ 2 ≤
            272 * (X : ℝ) * (1 + Real.log T_an) + 65536 * y⁻¹ ^ 2 * (1 + Real.log T_an) := by
        have h1 : ∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ ^ 2 ≤
            ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d % 8 = r),
              ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => sq_nonneg _
        have h2 : 272 * (X : ℝ) * (1 + Real.log y⁻¹) + 65536 * y⁻¹ ^ 2 * (1 + Real.log y⁻¹) ≤
            272 * (X : ℝ) * (1 + Real.log T_an) + 65536 * y⁻¹ ^ 2 * (1 + Real.log T_an) := by
          gcongr
        exact h1.trans (hms.trans h2)
      have hcs2 :
          (∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖) ^ 2 ≤
            ((17 * (X : ℝ) * (1 + Real.log T_an)) +
              (256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y⁻¹)) ^ 2 := by
        have hA : (S.card : ℝ) * (272 * (X : ℝ) * (1 + Real.log T_an)) ≤
            (17 * (X : ℝ) * (1 + Real.log T_an)) ^ 2 := by
          have h1 : 272 ≤ 17 ^ 2 := by norm_num
          have h2 : (S.card : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ 2 := by rw [sq]; gcongr
          have h3 : (1 + Real.log T_an) ≤ (1 + Real.log T_an) ^ 2 := by nlinarith
          calc
            (S.card : ℝ) * (272 * (X : ℝ) * (1 + Real.log T_an))
                = 272 * ((S.card : ℝ) * (X : ℝ)) * (1 + Real.log T_an) := by ring
            _ ≤ 17 ^ 2 * (X : ℝ) ^ 2 * (1 + Real.log T_an) ^ 2 := by gcongr; norm_num
            _ = (17 * (X : ℝ) * (1 + Real.log T_an)) ^ 2 := by ring
        have hB : (S.card : ℝ) * (65536 * y⁻¹ ^ 2 * (1 + Real.log T_an)) ≤
            (256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y⁻¹) ^ 2 := by
          have h3 : (1 + Real.log T_an) ≤ (1 + Real.log T_an) ^ 2 := by nlinarith
          have h4 : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt (Nat.cast_nonneg X)
          calc
            (S.card : ℝ) * (65536 * y⁻¹ ^ 2 * (1 + Real.log T_an))
                ≤ (X : ℝ) * (65536 * y⁻¹ ^ 2 * (1 + Real.log T_an)) := by gcongr
            _ ≤ (X : ℝ) * (65536 * y⁻¹ ^ 2 * (1 + Real.log T_an) ^ 2) := by gcongr
            _ = (256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y⁻¹) ^ 2 := by
                  rw [mul_pow, mul_pow, mul_pow, h4]; norm_num; ring
        have hsum_le_sq :
            (S.card : ℝ) * ∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ ^ 2 ≤
              (17 * (X : ℝ) * (1 + Real.log T_an)) ^ 2 +
                (256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y⁻¹) ^ 2 :=
          (mul_le_mul_of_nonneg_left hsum_sq_sub (Nat.cast_nonneg _)).trans
            (by rw [mul_add]; exact add_le_add hA hB)
        have hcross : 0 ≤ 2 * (17 * (X : ℝ) * (1 + Real.log T_an)) *
            (256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y⁻¹) := by positivity
        nlinarith
      have h_lin :
          ∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ ≤
            17 * (X : ℝ) * (1 + Real.log T_an) +
              256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y⁻¹ := by
        have hrhs_nn : 0 ≤ 17 * (X : ℝ) * (1 + Real.log T_an) +
            256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y⁻¹ := by positivity
        nlinarith
      rw [← Finset.sum_mul]
      calc
        (∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖) * y⁻¹
            ≤ (17 * (X : ℝ) * (1 + Real.log T_an) +
                256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y⁻¹) * y⁻¹ :=
              mul_le_mul_of_nonneg_right h_lin (inv_nonneg.mpr hy0.le)
        _ = 17 * (X : ℝ) * (1 + Real.log T_an) * y⁻¹ +
              256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y ^ (-2 : ℝ) := by
              rw [show y ^ (-2 : ℝ) = y⁻¹ * y⁻¹ by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
                ring]
              ring
    have hint_inv : ∫ y in Set.Ioc T_an⁻¹ 1, y⁻¹ = Real.log T_an := by
      rw [← intervalIntegral.integral_of_le hT_inv_le1,
        integral_inv_of_pos hT_inv_pos one_pos, one_div, inv_inv]
    have hint_rpow2 : ∫ y in Set.Ioc T_an⁻¹ 1, y ^ (-2 : ℝ) = T_an - 1 := by
      have hnot0 : (0 : ℝ) ∉ Set.uIcc T_an⁻¹ 1 := by
        rw [Set.uIcc_of_le hT_inv_le1]
        intro h
        linarith [(Set.mem_Icc.mp h).1]
      rw [← intervalIntegral.integral_of_le hT_inv_le1,
        _root_.integral_rpow (Or.inr ⟨by norm_num, hnot0⟩)]
      have h_pow : (T_an⁻¹) ^ (-1 : ℝ) = T_an := by
        rw [Real.rpow_neg_one, inv_inv]
      rw [show (-2 : ℝ) + 1 = (-1 : ℝ) by norm_num, Real.one_rpow, h_pow]
      ring
    have hi1 : IntegrableOn (fun y : ℝ => 17 * (X : ℝ) * (1 + Real.log T_an) * y⁻¹)
        (Set.Ioc T_an⁻¹ 1) := by
      have hc : ContinuousOn (fun y : ℝ => 17 * (X : ℝ) * (1 + Real.log T_an) * y⁻¹)
          (Set.Icc T_an⁻¹ 1) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun y hy =>
          (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1).ne')
      exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun y : ℝ => 256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y ^ (-2 : ℝ))
        (Set.Ioc T_an⁻¹ 1) := by
      have hc : ContinuousOn (fun y : ℝ => 256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y ^ (-2 : ℝ))
          (Set.Icc T_an⁻¹ 1) :=
        continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const fun y hy =>
          Or.inl (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1).ne')
      exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [h_sum_int]
    calc
      ∫ y in Set.Ioc T_an⁻¹ 1,
          ∑ d ∈ S, ‖liuTheta (fun n => w n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹
          ≤ ∫ y in Set.Ioc T_an⁻¹ 1,
              (17 * (X : ℝ) * (1 + Real.log T_an) * y⁻¹ +
               256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * y ^ (-2 : ℝ)) := h_mono
      _ = 17 * (X : ℝ) * (1 + Real.log T_an) * Real.log T_an +
            256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * (T_an - 1) := by
            rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul,
              MeasureTheory.integral_const_mul, hint_inv, hint_rpow2]
      _ ≤ 17 * (X : ℝ) * (1 + Real.log T_an) ^ 2 +
            256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * T_an := by
            have h1 : Real.log T_an ≤ 1 + Real.log T_an := by linarith
            have h2 : T_an - 1 ≤ T_an := by linarith
            have hA : 17 * (X : ℝ) * (1 + Real.log T_an) * Real.log T_an ≤
                17 * (X : ℝ) * (1 + Real.log T_an) ^ 2 := by
              calc
                17 * (X : ℝ) * (1 + Real.log T_an) * Real.log T_an
                    ≤ 17 * (X : ℝ) * (1 + Real.log T_an) * (1 + Real.log T_an) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = 17 * (X : ℝ) * (1 + Real.log T_an) ^ 2 := by ring
            have hB : 256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * (T_an - 1) ≤
                256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * T_an :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            exact add_le_add hA hB
  have hint_split : ∀ (d : ℕ) (hd : d ∈ S),
      ∫ y in Set.Ioc T_an⁻¹ 1,
        (‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ +
         ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖) * y⁻¹ =
      (∫ y in Set.Ioc T_an⁻¹ 1,
        ‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹) +
      (∫ y in Set.Ioc T_an⁻¹ 1,
        ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹) := by
    intro d hd
    have hwd1 : ∀ n : ℕ, ‖w₁ n * (jacobiSym (n : ℤ) d : ℂ)‖ ≤ 1 := by
      intro n; rw [norm_mul, Complex.norm_intCast]
      have hj1 : |jacobiSym (n : ℤ) d| ≤ 1 := by
        rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
      have hjr : |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 := by exact_mod_cast hj1
      calc
        ‖w₁ n‖ * |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 * 1 := mul_le_mul (hw1 n) hjr (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hwd2 : ∀ n : ℕ, ‖w₂ n * (jacobiSym (n : ℤ) d : ℂ)‖ ≤ 1 := by
      intro n; rw [norm_mul, Complex.norm_intCast]
      have hj1 : |jacobiSym (n : ℤ) d| ≤ 1 := by
        rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
      have hjr : |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 := by exact_mod_cast hj1
      calc
        ‖w₂ n‖ * |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 * 1 := mul_le_mul (hw2 n) hjr (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsub : Set.Icc T_an⁻¹ 1 ⊆ Set.Ioi 0 := fun y hy =>
      Set.mem_Ioi.mpr (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1)
    have hi1 : IntegrableOn
        (fun y : ℝ => ‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹)
        (Set.Ioc T_an⁻¹ 1) :=
      (((continuousOn_liuTheta (hwd1) hj0).mono hsub).norm.mul
        (continuousOn_inv₀.mono fun y hy => (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1).ne')).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn
        (fun y : ℝ => ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹)
        (Set.Ioc T_an⁻¹ 1) :=
      (((continuousOn_liuTheta (hwd2) hj0).mono hsub).norm.mul
        (continuousOn_inv₀.mono fun y hy => (lt_of_lt_of_le hT_inv_pos (Set.mem_Icc.mp hy).1).ne')).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hadd_eq : Set.EqOn
        (fun y : ℝ => (‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ +
          ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖) * y⁻¹)
        (fun y : ℝ => ‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹ +
          ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹)
        (Set.Ioc T_an⁻¹ 1) := fun y _ => by ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hadd_eq,
      MeasureTheory.integral_add hi1 hi2]
  have hw1_bd := hint_w w₁ hw1
  have hw2_bd := hint_w w₂ hw2
  calc
    ∑ d ∈ S, (if hd : d.Prime then
        let _ : Fact d.Prime := ⟨hd⟩
        let _ : NeZero (χ.conductor * d) :=
          ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hd.ne_zero⟩
        liuJ (χ.conductor * d) (primTwist q0 d χ) T_an else 0)
        ≤ ∑ d ∈ S, ((∫ y in Set.Ioc T_an⁻¹ 1,
            (‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ +
             ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖) * y⁻¹) + 16) := by
          refine Finset.sum_le_sum fun d hd => h_sum_term d hd
    _ = (∑ d ∈ S, ∫ y in Set.Ioc T_an⁻¹ 1,
            ‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹) +
          (∑ d ∈ S, ∫ y in Set.Ioc T_an⁻¹ 1,
            ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹) +
          16 * (S.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h_congr : ∑ d ∈ S, ∫ y in Set.Ioc T_an⁻¹ 1,
              (‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ +
               ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖) * y⁻¹ =
              (∑ d ∈ S, ∫ y in Set.Ioc T_an⁻¹ 1,
                ‖liuTheta (fun n => w₁ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹) +
              ∑ d ∈ S, ∫ y in Set.Ioc T_an⁻¹ 1,
                ‖liuTheta (fun n => w₂ n * (jacobiSym (n : ℤ) d : ℂ)) j0 y‖ * y⁻¹ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d hd => hint_split d hd
          rw [h_congr]; ring
    _ ≤ (17 * (X : ℝ) * (1 + Real.log T_an) ^ 2 + 256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * T_an) +
          (17 * (X : ℝ) * (1 + Real.log T_an) ^ 2 + 256 * Real.sqrt (X : ℝ) * (1 + Real.log T_an) * T_an) +
          16 * (X : ℝ) := by gcongr
    _ ≤ 550 * (1 + Real.log T_an) * ((X : ℝ) * (1 + Real.log T_an) + Real.sqrt (X : ℝ) * T_an) := by
          have hX16 : (X : ℝ) ≤ (X : ℝ) * (1 + Real.log T_an) ^ 2 := by
            have h1 : 1 ≤ (1 + Real.log T_an) ^ 2 := by nlinarith
            nlinarith
          have h_nn1 : 0 ≤ (X : ℝ) * (1 + Real.log T_an) ^ 2 := by positivity
          have h_nn2 : 0 ≤ Real.sqrt (X : ℝ) * (1 + Real.log T_an) * T_an := by positivity
          nlinarith

end RHAssembly.PartVI.Prop46_2

