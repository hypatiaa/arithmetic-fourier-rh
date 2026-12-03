import PartVIMellinAndBox
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Part VI Analytic Handoff: `Proposition 46.2 -> Lemma 46.1` (`arXiv:2611.38136v1`)

Constructs and closes the Part VI analytic handoff of Baiying Liu's RH architecture
(`arXiv:2611.38136v1`, §2.1 p. 13 and §§46.1–46.2 pp. 546–549) inside Lean 4.35.0:

1. **Prescribed prime class & `BadTwistBox`:**
   - `LiuPrimeClass q0 d0 := {d | d.Prime ∧ d % q0 = d0 % q0}`
   - `twistChar q0 d χ := χ.changeLevel _ * (legendreDirichletChar d).changeLevel _`
   - `BadTwistBox q0 d0 β H0`: primes `d ∈ LiuPrimeClass q0 d0` for which some
     character `χ : DirichletCharacter ℂ q0` has a twisted zero `L(s, χ(·/d)) = 0` in
     `{β ≤ Re s, |Im s| ≤ H0}`.
   - Proves simultaneous twisted nonvanishing for `d ∉ BadTwistBox q0 d0 β H0` and
     equivalence on `Re s > 0` with the primitive inducing character (`§46.2`, p. 548).
2. **Canonical subtraction constant `liuCSub q0 d` & remainder inequality translation:**
   - Identifies `c_sub d` with Liu's `c_{d,q0} = (D(1) - 1) / φ(q0)` (`§2.1` p. 13, `§46.1` p. 546)
     and proves `((liuCSub q0 d : ℝ) : ℂ) = (liuD q0 d 1 - 1) / φ(q0)`.
   - Translates Lean's positivity inequality `0 ≤ (-1) * (x * R x) * x^(-β) + C_pos`
     to `R x ≤ C_pos * x^(β - 1)`, and shows both direct Mellin handling of `C_pos`
     (`C_pos / (s - β)`) and absorption into `x^(β' - 1)` for `β < β'`.
3. **Full Mellin identity `(106)` and unconditional Lean closure of `Lemma 46.1`:**
   - Proves `liu_eq_106_mellin_identity` (`1 < Re s`) and `lemma_46_1_nonvanishing_of_good_prime`:
     for any `d ∈ LiuPrimeClass q0 d0` with `d ∉ BadTwistBox q0 d0 β H0` and normalized
     constant `liuCSub q0 d`, one-sided Mellin positivity of `liuLegendreRemainder q0 d`
     implies `riemannZeta s ≠ 0` on `{β < Re s, |Im s| ≤ H0}`.
4. **Explicit isolation of the first missing analytic theorems (`Prop 46.2`):**
   - `Prop46_2_BadTwistCountObligation q0 d0`: power-saving count `#{d ≤ X : d ∈ BadTwistBox} ≤ C X^{1 - δ}`.
   - `DirichletAPReciprocalDivergence q0 d0`: `¬ Summable (1 / d)` over `LiuPrimeClass q0 d0`.

Attribution:
- Mathematical source: Baiying Liu (`arXiv:2611.38136v1`, §2.1, §§46.1–46.2).
- Reuses `Verified.lean` (`PositiveLaplace`, `PoleCompensation`) and `OneSidedMellinBridge`.
- Prepared for `saphir` (Vision seat).
-/

noncomputable section

namespace RHAssembly.PartVI.AnalyticBridge

open Complex MeasureTheory Set Finset Filter Topology ArithmeticFunction DirichletCharacter
open scoped Classical
open RHAssembly
open RHAssembly.LiuSpine
open RHAssembly.PartVI
open RHAssembly.EllipticCompare
open RHAssembly.PartVI.MellinBox

/-! ### 1. Prescribed Prime Class, Legendre Twist, and `BadTwistBox` -/

/-- Liu's prescribed prime class `P = {d prime : d ≡ d0 (mod q0)}` (`§46.2`, p. 548). -/
def LiuPrimeClass (q0 d0 : ℕ) : Set ℕ :=
  {d : ℕ | d.Prime ∧ d % q0 = d0 % q0}

/-- Modulus hypotheses from Liu `§46.1` (`p. 546`): `8 ∣ q0`, reduced class
`d0 ≡ 7 (mod 8)`, and `Nat.Coprime d0 q0`. -/
def LiuModulusHyp (q0 d0 : ℕ) : Prop :=
  0 < q0 ∧ 8 ∣ q0 ∧ d0 % 8 = 7 ∧ Nat.Coprime d0 q0

/-- Liu's canonical modulus `q0 = 18480` and residue `d0 = 9239` satisfy `LiuModulusHyp`. -/
theorem liu_modulus_hyp_18480 : LiuModulusHyp 18480 9239 := by
  have h := liu_modulus_anchor
  refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1⟩

lemma liuPrimeClass_mod_eight {q0 d0 d : ℕ} (hmod : LiuModulusHyp q0 d0)
    (hd : d ∈ LiuPrimeClass q0 d0) :
    d % 8 = 7 := by
  have h8 : d % 8 = (d % q0) % 8 := (Nat.mod_mod_of_dvd d hmod.2.1).symm
  have hd08 : (d0 % q0) % 8 = d0 % 8 := Nat.mod_mod_of_dvd d0 hmod.2.1
  rw [h8, hd.2, hd08, hmod.2.2.1]

lemma liuPrimeClass_ne_two {q0 d0 d : ℕ} (hmod : LiuModulusHyp q0 d0)
    (hd : d ∈ LiuPrimeClass q0 d0) :
    d ≠ 2 := by
  have h8 := liuPrimeClass_mod_eight hmod hd
  omega

lemma liuPrimeClass_coprime {q0 d0 d : ℕ} (hmod : LiuModulusHyp q0 d0)
    (hd : d ∈ LiuPrimeClass q0 d0) :
    Nat.Coprime d q0 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm d q0, Nat.gcd_rec q0 d, hd.2,
    ← Nat.gcd_rec q0 d0, Nat.gcd_comm q0 d0]
  exact hmod.2.2.2.gcd_eq_one

lemma liuModulusHyp_two_le {q0 d0 : ℕ} (hmod : LiuModulusHyp q0 d0) : 2 ≤ q0 := by
  obtain ⟨hq0, h8, _, _⟩ := hmod
  exact le_trans (by norm_num) (Nat.le_of_dvd hq0 h8)

/-- The Legendre symbol modulo prime `d` viewed as a complex Dirichlet character
`ZMod d →*₀ ℂ`. -/
def legendreDirichletChar (d : ℕ) [Fact d.Prime] : DirichletCharacter ℂ d :=
  MulChar.ringHomComp (quadraticChar (ZMod d)) (Int.castRingHom ℂ)

lemma legendreDirichletChar_apply_int (d : ℕ) [Fact d.Prime] (k : ℤ) :
    legendreDirichletChar d (k : ZMod d) = (legendreSym d k : ℂ) := by
  simp only [legendreDirichletChar, MulChar.ringHomComp_apply, legendreSym, eq_intCast]

lemma legendreDirichletChar_apply_nat (d n : ℕ) [Fact d.Prime] :
    legendreDirichletChar d (n : ZMod d) = (legendreSym d (n : ℤ) : ℂ) := by
  simpa using legendreDirichletChar_apply_int d (n : ℤ)

lemma legendreDirichletChar_sq (d : ℕ) [Fact d.Prime] :
    legendreDirichletChar d ^ 2 = 1 := by
  ext x
  have h1 : (1 : DirichletCharacter ℂ d) (x : ZMod d) = 1 := MulChar.one_apply x.isUnit
  have hp : (legendreDirichletChar d ^ 2) (x : ZMod d) =
      ((quadraticChar (ZMod d) x : ℤ) : ℂ) ^ 2 := by
    rw [sq, MulChar.mul_apply, legendreDirichletChar, MulChar.ringHomComp_apply]
    simp [sq]
  rw [h1, hp]
  exact_mod_cast quadraticChar_sq_one x.ne_zero

lemma legendreDirichletChar_ne_one {d : ℕ} [Fact d.Prime] (hd2 : d ≠ 2) :
    legendreDirichletChar d ≠ 1 := by
  have hrc : ringChar (ZMod d) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n d]
    exact hd2
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) hrc
  intro h1
  have ha0 : IsUnit a := isUnit_iff_ne_zero.mpr (by rintro rfl; simp at ha)
  have hval := DFunLike.congr_fun h1 a
  simp only [legendreDirichletChar, MulChar.ringHomComp_apply,
    MulChar.one_apply ha0, ha] at hval
  norm_num at hval

/-- The quadratic twist `χ(·) (·/d)` as a Dirichlet character modulo `q0 * d`
(`§46.1`, p. 546). -/
def twistChar (q0 d : ℕ) [Fact d.Prime] (χ : DirichletCharacter ℂ q0) :
    DirichletCharacter ℂ (q0 * d) :=
  χ.changeLevel (Nat.dvd_mul_right q0 d) *
    (legendreDirichletChar d).changeLevel (Nat.dvd_mul_left d q0)

lemma twistChar_apply_int (q0 d : ℕ) [NeZero q0] [Fact d.Prime]
    (χ : DirichletCharacter ℂ q0) (k : ℤ) :
    twistChar q0 d χ (k : ZMod (q0 * d)) = χ (k : ZMod q0) * (legendreSym d k : ℂ) := by
  by_cases hk : IsCoprime k ((q0 * d : ℕ) : ℤ)
  · have hk' : IsCoprime k ((q0 * d : ℕ) : ℕ) := by
      simpa using hk
    rw [twistChar, MulChar.mul_apply,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (Nat.dvd_mul_right q0 d) hk,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' (legendreDirichletChar d)
        (Nat.dvd_mul_left d q0) hk,
      legendreDirichletChar_apply_int]
  · have hleft : twistChar q0 d χ (k : ZMod (q0 * d)) = 0 :=
      (DirichletCharacter.apply_eq_zero_iff (twistChar q0 d χ) k).mpr hk
    have hnot : ¬ (IsCoprime k (q0 : ℤ) ∧ IsCoprime k (d : ℤ)) := by
      intro ⟨h1, h2⟩
      exact hk (by push_cast; exact h1.mul_right h2)
    rw [not_and_or] at hnot
    rw [hleft]
    rcases hnot with h1 | h2
    · have hc : χ (k : ZMod q0) = 0 := (DirichletCharacter.apply_eq_zero_iff χ k).mpr h1
      simp [hc]
    · have h0 : legendreDirichletChar d (k : ZMod d) = 0 :=
        (DirichletCharacter.apply_eq_zero_iff (legendreDirichletChar d) k).mpr h2
      rw [legendreDirichletChar_apply_int] at h0
      simp [h0]

lemma twistChar_apply_nat (q0 d n : ℕ) [NeZero q0] [Fact d.Prime]
    (χ : DirichletCharacter ℂ q0) :
    twistChar q0 d χ (n : ZMod (q0 * d)) = χ (n : ZMod q0) * (legendreSym d (n : ℤ) : ℂ) := by
  simpa using twistChar_apply_int q0 d χ (n : ℤ)

/-- Every twisted character `χ(·)(·/d)` is nonprincipal when `d ≠ 2` and `Nat.Coprime d q0`
(`§46.1`, p. 546: "No twisted character in this sum is principal"). -/
theorem twistChar_ne_one {q0 d : ℕ} [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) (χ : DirichletCharacter ℂ q0) :
    twistChar q0 d χ ≠ 1 := by
  intro h
  have hrc : ringChar (ZMod d) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n d]
    exact hd2
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) hrc
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hca : (a.val : ZMod d) = a := ZMod.natCast_zmod_val a
  obtain ⟨z, hzd, hzq⟩ := Nat.chineseRemainder hcop a.val 1
  have hzd' : (z : ZMod d) = a := by
    rw [← hca]
    exact (ZMod.natCast_eq_natCast_iff z a.val d).mpr hzd
  have hzq' : (z : ZMod q0) = 1 := by
    rw [← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff z 1 q0).mpr hzq
  have hc_d : IsCoprime (z : ℤ) (d : ℤ) := by
    rw [isCoprime_comm, ← ZMod.coe_int_isUnit_iff_isCoprime]
    simpa [hzd'] using isUnit_iff_ne_zero.mpr ha0
  have hc_q : IsCoprime (z : ℤ) (q0 : ℤ) := by
    rw [isCoprime_comm, ← ZMod.coe_int_isUnit_iff_isCoprime]
    simp [hzq']
  have hc_qd : IsUnit ((z : ℕ) : ZMod (q0 * d)) := by
    rw [← Int.cast_natCast, ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm]
    rw [Nat.cast_mul]
    exact hc_q.mul_right hc_d
  have hval := DFunLike.congr_fun h (z : ZMod (q0 * d))
  rw [MulChar.one_apply hc_qd, twistChar_apply_nat, hzq', map_one, one_mul,
    ← legendreDirichletChar_apply_nat, hzd'] at hval
  simp only [legendreDirichletChar, MulChar.ringHomComp_apply, ha] at hval
  norm_num at hval

/-- Liu's exceptional set `BadTwistBox q0 d0 β H0` (`§46.2`, p. 549): primes
`d ∈ LiuPrimeClass q0 d0` for which at least one twist `χ(·/d)` (`χ mod q0`) has a zero
in `{s : ℂ | β ≤ s.re ∧ |s.im| ≤ H0}`. -/
def BadTwistBox (q0 d0 : ℕ) [NeZero q0] (β H0 : ℝ) : Set ℕ :=
  {d : ℕ | d ∈ LiuPrimeClass q0 d0 ∧
    ∃ (hd : d.Prime) (χ : DirichletCharacter ℂ q0) (s : ℂ),
      β ≤ s.re ∧ |s.im| ≤ H0 ∧
      let _ : Fact d.Prime := ⟨hd⟩
      let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hd.ne_zero⟩
      DirichletCharacter.LFunction (twistChar q0 d χ) s = 0}

/-- **Astra Item 1:** Being in `LiuPrimeClass q0 d0` and outside `BadTwistBox q0 d0 β H0`
supplies the exact simultaneous twisted nonvanishing on `{β ≤ Re s, |Im s| ≤ H0}`
consumed by `Lemma 46.1`. -/
theorem good_prime_twisted_LFunction_ne_zero {q0 d0 d : ℕ} [NeZero q0] {β H0 : ℝ}
    (hdP : d ∈ LiuPrimeClass q0 d0) (hdB : d ∉ BadTwistBox q0 d0 β H0) :
    let _ : Fact d.Prime := ⟨hdP.1⟩
    let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hdP.1.ne_zero⟩
    ∀ (χ : DirichletCharacter ℂ q0) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H0 →
      DirichletCharacter.LFunction (twistChar q0 d χ) s ≠ 0 := by
  intro _ _ χ s hs_re hs_im hzero
  exact hdB ⟨hdP, hdP.1, χ, s, hs_re, hs_im, hzero⟩

/-- Reconciles §46.1 (`mod q0 * d`) and §46.2 (primitive conductor `Q = cond(ξ^*) d`, p. 548):
for `0 < Re s` and `ψ ≠ 1`, `L(s, ψ) = 0 ↔ L(s, ψ.primitiveCharacter) = 0` because every removed
Euler factor `1 - ψ*(p) p^{-s}` satisfies `|ψ*(p) p^{-s}| ≤ p^{-Re s} < 1`. -/
theorem LFunction_eq_zero_iff_primitiveCharacter {N : ℕ} [NeZero N]
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction ψ s = 0 ↔
      let _ : NeZero ψ.conductor := ⟨DirichletCharacter.conductor_ne_zero ψ⟩
      DirichletCharacter.LFunction ψ.primitiveCharacter s = 0 := by
  have hne : NeZero ψ.conductor := ⟨DirichletCharacter.conductor_ne_zero ψ⟩
  dsimp only
  have hprim_ne : ψ.primitiveCharacter ≠ 1 := by
    intro h1
    apply hψ
    rw [← ψ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
  have hchange := DirichletCharacter.LFunction_changeLevel ψ.conductor_dvd_level
    ψ.primitiveCharacter (Or.inl hprim_ne) (s := s)
  rw [ψ.changeLevel_primitiveCharacter] at hchange
  have hprod_ne : (∏ p ∈ N.primeFactors, (1 - ψ.primitiveCharacter p * (p : ℂ) ^ (-s))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hnorm : ‖ψ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos]
      have h1 : ‖ψ.primitiveCharacter (p : ZMod ψ.conductor)‖ ≤ 1 :=
        ψ.primitiveCharacter.norm_le_one _
      have h2 : (p : ℝ) ^ (-s).re < 1 := by
        simp only [Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) h1).trans_lt h2
    intro hzero
    have heq : ψ.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := sub_eq_zero.mp hzero |>.symm
    rw [heq, norm_one] at hnorm
    linarith
  rw [hchange, mul_eq_zero]
  exact ⟨fun h => h.resolve_right hprod_ne, fun h => Or.inl h⟩

theorem LFunction_twistChar_eq_zero_iff_primitive {q0 d : ℕ} [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) (χ : DirichletCharacter ℂ q0)
    {s : ℂ} (hs : 0 < s.re) :
    let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
    let _ : NeZero (twistChar q0 d χ).conductor :=
      ⟨DirichletCharacter.conductor_ne_zero (twistChar q0 d χ)⟩
    DirichletCharacter.LFunction (twistChar q0 d χ) s = 0 ↔
      DirichletCharacter.LFunction (twistChar q0 d χ).primitiveCharacter s = 0 := by
  dsimp only
  have hne : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
  exact LFunction_eq_zero_iff_primitiveCharacter (twistChar_ne_one hd2 hcop χ) hs

/-! ### 2. Normalized `F_χ`, `D(s)`, `liuCSub`, and Remainder Inequality Translation -/

/-- Liu's regularized factor `F_χ(s)` (`§2.1` p. 13, `§46.1` p. 546):
`LFunctionTrivChar₁ N s` when `χ = 1`, and `LFunction χ s` when `χ ≠ 1`. -/
def liuF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else DirichletCharacter.LFunction χ

lemma differentiable_liuF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (liuF χ) := by
  unfold liuF
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ N
  · exact DirichletCharacter.differentiable_LFunction hχ

lemma analyticAt_liuF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    AnalyticAt ℂ (liuF χ) s :=
  (differentiable_liuF χ).analyticAt s

lemma liuF_ne_zero_of_one_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 ≤ s.re) : liuF χ s ≠ 0 := by
  unfold liuF
  split_ifs with hχ
  · by_cases hs1 : s = 1
    · subst s
      exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ N)
          (Or.inr hs1) hs)
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs

lemma liuF_one_eq_mul_riemannZeta (q0 : ℕ) [NeZero q0] {s : ℂ} (hs : s ≠ 1) :
    liuF (1 : DirichletCharacter ℂ q0) s =
      (s - 1) * ((∏ p ∈ q0.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s) := by
  simp only [liuF, ↓reduceIte, DirichletCharacter.LFunctionTrivChar₁,
    Function.update_of_ne hs, DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs]

/-- Product of all untwisted regularized factors `∏_{χ mod q0} F_χ(s)`. -/
def liuUntwistedProd (q0 : ℕ) [NeZero q0] (s : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ q0, liuF χ s

lemma differentiable_liuUntwistedProd (q0 : ℕ) [NeZero q0] :
    Differentiable ℂ (liuUntwistedProd q0) := by
  intro s
  unfold liuUntwistedProd
  exact DifferentiableAt.fun_finsetProd fun χ _ => (differentiable_liuF χ) s

lemma liuUntwistedProd_ne_zero_of_one_le_re (q0 : ℕ) [NeZero q0] {s : ℂ} (hs : 1 ≤ s.re) :
    liuUntwistedProd q0 s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun χ _ => liuF_ne_zero_of_one_le_re χ hs

lemma riemannZeta_ne_zero_of_liuUntwistedProd_ne_zero (q0 : ℕ) [NeZero q0]
    {s : ℂ} (hs_pos : 0 < s.re) (hprod : liuUntwistedProd q0 s ≠ 0) :
    riemannZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s; exact riemannZeta_one_ne_zero
  have hF1 : liuF (1 : DirichletCharacter ℂ q0) s ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod 1 (Finset.mem_univ 1)
  rw [liuF_one_eq_mul_riemannZeta q0 hs1] at hF1
  intro hz
  simp [hz] at hF1

/-- Sum of twisted logarithmic derivatives `∑_{χ mod q0} L'(s, χ(·/d)) / L(s, χ(·/d))`. -/
def liuTwistedLogDeriv (q0 d : ℕ) [NeZero q0] [Fact d.Prime] (s : ℂ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q0,
    deriv (DirichletCharacter.LFunction (twistChar q0 d χ)) s /
      DirichletCharacter.LFunction (twistChar q0 d χ) s

/-- Liu's logarithmic-derivative difference sum (`§2.1` p. 13, `§46.1` p. 546):
`D(s) = ∑_{χ mod q0} (L'(s, χ(·/d)) / L(s, χ(·/d)) - F'_χ(s) / F_χ(s))`.
Since every twisted character `twistChar q0 d χ` is nonprincipal (`twistChar_ne_one`),
its regularized factor equals `L(s, χ(·/d))`. -/
def liuD (q0 d : ℕ) [NeZero q0] [Fact d.Prime] (s : ℂ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q0,
    (deriv (DirichletCharacter.LFunction (twistChar q0 d χ)) s /
        DirichletCharacter.LFunction (twistChar q0 d χ) s -
      deriv (liuF χ) s / liuF χ s)

/-- Canonical Liu subtraction constant `c_{d,q0} = (D(1) - 1) / φ(q0)` (`§2.1` p. 13,
`§46.1` p. 546), defined as an unconditional function `ℕ → ℝ` for `q0` and `d`. -/
def liuCSub (q0 d : ℕ) : ℝ :=
  if hq : 0 < q0 then
    if hd : d.Prime then
      letI : NeZero q0 := ⟨hq.ne'⟩
      letI : Fact d.Prime := ⟨hd⟩
      ((liuD q0 d 1 - 1) / (Nat.totient q0 : ℂ)).re
    else 0
  else 0

lemma analyticAt_liuTwistedLogDeriv (q0 d : ℕ) [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) {s : ℂ}
    (htwist : ∀ χ : DirichletCharacter ℂ q0,
      let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
      DirichletCharacter.LFunction (twistChar q0 d χ) s ≠ 0) :
    AnalyticAt ℂ (liuTwistedLogDeriv q0 d) s := by
  have _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
  unfold liuTwistedLogDeriv
  refine Finset.analyticAt_fun_sum _ fun χ _ => ?_
  have hdiff := DirichletCharacter.differentiable_LFunction (twistChar_ne_one hd2 hcop χ)
  exact (hdiff.analyticAt s).deriv.div (hdiff.analyticAt s) (htwist χ)

lemma analyticAt_liuD (q0 d : ℕ) [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) {s : ℂ}
    (htwist : ∀ χ : DirichletCharacter ℂ q0,
      let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
      DirichletCharacter.LFunction (twistChar q0 d χ) s ≠ 0)
    (huntwist : ∀ χ : DirichletCharacter ℂ q0, liuF χ s ≠ 0) :
    AnalyticAt ℂ (liuD q0 d) s := by
  have _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
  unfold liuD
  refine Finset.analyticAt_fun_sum _ fun χ _ => ?_
  have htw := DirichletCharacter.differentiable_LFunction (twistChar_ne_one hd2 hcop χ)
  have huf := differentiable_liuF χ
  exact ((htw.analyticAt s).deriv.div (htw.analyticAt s) (htwist χ)).sub
    ((huf.analyticAt s).deriv.div (huf.analyticAt s) (huntwist χ))

lemma liuD_eq_twisted_sub_untwisted (q0 d : ℕ) [NeZero q0] [Fact d.Prime] (s : ℂ) :
    liuD q0 d s =
      liuTwistedLogDeriv q0 d s - ∑ χ : DirichletCharacter ℂ q0, deriv (liuF χ) s / liuF χ s := by
  unfold liuD liuTwistedLogDeriv
  rw [Finset.sum_sub_distrib]

/-- **Dirichlet series identity (`p. 547`):** For `Re s > 1`,
`∑ λ(n) n^{-s} = (D(s) + (s - 1)⁻¹) / φ(q0)`. -/
theorem liu_dirichlet_series_identity {q0 d : ℕ} (hq2 : 2 ≤ q0) [NeZero q0] [Fact d.Prime]
    (_hd2 : d ≠ 2) (_hcop : Nat.Coprime d q0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (liuLegendreWeight q0 d n : ℂ)) s =
      (liuD q0 d s + (s - 1)⁻¹) / (Nat.totient q0 : ℂ) := by
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs
  have hterm : ∀ n : ℕ,
      (liuLegendreWeight q0 d n : ℂ) =
        (Nat.totient q0 : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q0,
            (χ (n : ZMod q0) * (ArithmeticFunction.vonMangoldt n : ℂ) -
              twistChar q0 d χ (n : ZMod (q0 * d)) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
    intro n
    have hmod : (n : ZMod q0) = 1 ↔ n % q0 = 1 := by
      have h1 : (1 : ℕ) % q0 = 1 := Nat.mod_eq_of_lt hq2
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', h1]
    have hres := ArithmeticFunction.vonMangoldt.residueClass_apply (isUnit_one : IsUnit (1 : ZMod q0)) n
    have hres_val : (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod q0) n : ℂ) =
        if n % q0 = 1 then (ArithmeticFunction.vonMangoldt n : ℂ) else 0 := by
      simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
        hmod]
      split_ifs <;> simp
    rw [hres_val] at hres
    have hlam : (liuLegendreWeight q0 d n : ℂ) =
        (if n % q0 = 1 then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) *
          (1 - (legendreSym d (n : ℤ) : ℂ)) := by
      unfold liuLegendreWeight liuLambda
      split_ifs
      · push_cast; ring
      · simp
    rw [hlam, hres]
    simp only [mul_assoc, Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hinv : χ (1 : ZMod q0)⁻¹ = 1 := by simp
    rw [hinv, one_mul, twistChar_apply_nat q0 d n χ]
    ring
  have hfun : (fun n : ℕ => (liuLegendreWeight q0 d n : ℂ)) =
      (Nat.totient q0 : ℂ)⁻¹ •
        ∑ χ : DirichletCharacter ℂ q0,
          (((fun n : ℕ => χ (n : ZMod q0)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) -
            ((fun n : ℕ => twistChar q0 d χ (n : ZMod (q0 * d))) *
              (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)))) := by
    ext n
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
    exact hterm n
  have hs_sum : ∀ χ : DirichletCharacter ℂ q0,
      LSeriesSummable
        (((fun n : ℕ => χ (n : ZMod q0)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) -
          ((fun n : ℕ => twistChar q0 d χ (n : ZMod (q0 * d))) *
            (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)))) s := fun χ =>
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).sub
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (twistChar q0 d χ) hs)
  rw [hfun, LSeries_smul, LSeries_sum fun χ _ => hs_sum χ]
  have hdiff : ∀ χ : DirichletCharacter ℂ q0,
      LSeries (((fun n : ℕ => χ (n : ZMod q0)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) -
        ((fun n : ℕ => twistChar q0 d χ (n : ZMod (q0 * d))) *
          (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)))) s =
      deriv (DirichletCharacter.LFunction (twistChar q0 d χ)) s /
          DirichletCharacter.LFunction (twistChar q0 d χ) s -
        deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
    intro χ
    rw [LSeries_sub (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (twistChar q0 d χ) hs)]
    rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
      DirichletCharacter.LSeries_twist_vonMangoldt_eq (twistChar q0 d χ) hs,
      ← DirichletCharacter.LFunction_eq_LSeries χ hs,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      ← DirichletCharacter.LFunction_eq_LSeries (twistChar q0 d χ) hs,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (twistChar q0 d χ) hs]
    ring
  simp_rw [hdiff]
  rw [inv_mul_eq_div]
  congr 1
  have h1 : ∀ χ : DirichletCharacter ℂ q0,
      deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
        deriv (liuF χ) s / liuF χ s - (if χ = 1 then (s - 1)⁻¹ else 0) := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      have hderiv1 := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q0 hs1
      have hval1 : liuF (1 : DirichletCharacter ℂ q0) s =
          (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q0) s := by
        simp [liuF, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
          DirichletCharacter.LFunctionTrivChar]
      have hL1 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q0) s ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hs1) hs.le
      have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hderiv_liuF : deriv (liuF (1 : DirichletCharacter ℂ q0)) s =
          (s - 1) * deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q0)) s +
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q0) s := by
        simpa [liuF, DirichletCharacter.LFunctionTrivChar] using hderiv1
      rw [hderiv_liuF, hval1]
      field_simp [hsub1, hL1]
      ring
    · rw [ite_eq_right_iff.mpr (fun h => (hχ h).elim)]
      simp [liuF, hχ]
  calc
    ∑ χ : DirichletCharacter ℂ q0,
        (deriv (DirichletCharacter.LFunction (twistChar q0 d χ)) s /
            DirichletCharacter.LFunction (twistChar q0 d χ) s -
          deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
        = ∑ χ : DirichletCharacter ℂ q0,
            ((deriv (DirichletCharacter.LFunction (twistChar q0 d χ)) s /
                DirichletCharacter.LFunction (twistChar q0 d χ) s -
              deriv (liuF χ) s / liuF χ s) +
              (if χ = 1 then (s - 1)⁻¹ else 0)) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [h1 χ]
          ring
    _ = liuD q0 d s + ∑ χ : DirichletCharacter ℂ q0, (if χ = 1 then (s - 1)⁻¹ else 0) := by
          rw [Finset.sum_add_distrib]
          rfl
    _ = liuD q0 d s + (s - 1)⁻¹ := by
          simp [Finset.sum_ite_eq']

/-- Reality of `D(1)` (`§46.1`, p. 546): proved directly by taking the real limit
along `x ↓ 1` of the real-valued Dirichlet series identity. -/
lemma liuD_one_im_eq_zero {q0 d : ℕ} (hq2 : 2 ≤ q0) [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) :
    (liuD q0 d 1).im = 0 := by
  have htw1 : ∀ χ : DirichletCharacter ℂ q0,
      DirichletCharacter.LFunction (twistChar q0 d χ) 1 ≠ 0 := fun χ =>
    DirichletCharacter.LFunction_apply_one_ne_zero (twistChar_ne_one hd2 hcop χ)
  have hu1 : ∀ χ : DirichletCharacter ℂ q0, liuF χ 1 ≠ 0 := fun χ =>
    liuF_ne_zero_of_one_le_re χ (by norm_num)
  have hcont : ContinuousAt (fun x : ℝ => (liuD q0 d (x : ℂ)).im) 1 := by
    have ha : ContinuousAt (liuD q0 d) ((1 : ℝ) : ℂ) := by
      simpa using (analyticAt_liuD q0 d hd2 hcop htw1 hu1).continuousAt
    have hcomp : ContinuousAt (liuD q0 d ∘ (Complex.ofReal : ℝ → ℂ)) 1 :=
      ContinuousAt.comp ha Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_im.continuousAt.comp hcomp
  have hreal_im : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), (liuD q0 d (x : ℂ)).im = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hxc : 1 < (x : ℂ).re := by simpa using hx
    have hid := liu_dirichlet_series_identity hq2 hd2 hcop hxc
    have hD_eq : liuD q0 d (x : ℂ) =
        (Nat.totient q0 : ℂ) * LSeries (fun n => (liuLegendreWeight q0 d n : ℂ)) (x : ℂ) -
          ((x : ℂ) - 1)⁻¹ := by
      have hphi : (Nat.totient q0 : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
      rw [hid, mul_div_cancel₀ _ hphi, add_sub_cancel_right]
    have hL_im : (LSeries (fun n => (liuLegendreWeight q0 d n : ℂ)) (x : ℂ)).im = 0 := by
      rw [LSeries]
      have hsum : Summable (fun n : ℕ =>
          LSeries.term (fun n => (liuLegendreWeight q0 d n : ℂ)) (x : ℂ) n) := by
        refine Summable.of_norm_bounded
          (g := fun n : ℕ => 2 * ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (x : ℂ) n‖) ?_ ?_
        · exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hxc).norm.mul_left 2
        · intro n
          by_cases hn : n = 0
          · simp [hn]
          · simp only [LSeries.term_of_ne_zero hn, norm_div]
            rw [← mul_div_assoc]
            gcongr
            have hχ : ∀ k : ℕ, |(legendreSym d (k : ℤ) : ℝ)| ≤ 1 := fun k =>
              abs_legendreSym_le_one d (k : ℤ)
            have h0 := liuLambda_nonneg (q0 := q0) hχ n
            have h2 := liuLambda_le_two_vonMangoldt (q0 := q0) hχ n
            unfold liuLegendreWeight
            rw [Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg h0, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact h2
      rw [Complex.im_tsum hsum]
      have hzero : ∀ n : ℕ,
          (LSeries.term (fun n => (liuLegendreWeight q0 d n : ℂ)) (x : ℂ) n).im = 0 := by
        intro n
        by_cases hn : n = 0
        · simp [hn]
        · rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
            ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_im]
      simp [hzero]
    have hphi_im : ((Nat.totient q0 : ℂ) *
        LSeries (fun n => (liuLegendreWeight q0 d n : ℂ)) (x : ℂ)).im = 0 := by
      simp [Complex.mul_im, hL_im]
    have hinv_im : (((x : ℂ) - 1)⁻¹).im = 0 := by
      have : ((x : ℂ) - 1)⁻¹ = (((x - 1 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [hD_eq, Complex.sub_im, hphi_im, hinv_im, sub_zero]
  have h1 : Tendsto (fun x : ℝ => (liuD q0 d (x : ℂ)).im) (𝓝[>] 1) (𝓝 (liuD q0 d ((1 : ℝ) : ℂ)).im) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ => (liuD q0 d (x : ℂ)).im) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (hreal_im.mono fun _ h => h.symm)
  simpa using tendsto_nhds_unique h1 hlim

/-- Complex equality `((liuCSub q0 d : ℝ) : ℂ) = (liuD q0 d 1 - 1) / φ(q0)`. -/
theorem liuCSub_complex_eq {q0 d : ℕ} (hq2 : 2 ≤ q0) [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) :
    ((liuCSub q0 d : ℝ) : ℂ) = (liuD q0 d 1 - 1) / (Nat.totient q0 : ℂ) := by
  have hq0 : 0 < q0 := by omega
  have hd : d.Prime := Fact.out
  have him : ((liuD q0 d 1 - 1) / (Nat.totient q0 : ℂ)).im = 0 := by
    have hD_im := liuD_one_im_eq_zero hq2 hd2 hcop
    have h1 : (liuD q0 d 1 - 1).im = 0 := by simp [hD_im]
    have heq : (liuD q0 d 1 - 1) / (Nat.totient q0 : ℂ) =
        (liuD q0 d 1 - 1) * (((Nat.totient q0 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [div_eq_mul_inv]
      push_cast
      rfl
    rw [heq, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, h1]
    ring
  simp only [liuCSub, hq0, hd, ↓reduceDIte]
  exact Complex.ext rfl him.symm

/-- **Astra Item 2 (translation):** For `x > 0`, Lean's positivity premise
`0 ≤ (-1) * (x * R x) * x^(-β) + C_pos` is equivalent to `R x ≤ C_pos * x^(β - 1)`. -/
theorem positivity_premise_iff_remainder_le {R : ℝ → ℝ} {β C_pos x : ℝ} (hx : 0 < x) :
    0 ≤ (-1 : ℝ) * (x * R x) * x ^ (-β) + C_pos ↔ R x ≤ C_pos * x ^ (β - 1) := by
  have h1 : x * x ^ (-β) = x ^ (1 - β) := by
    calc
      x * x ^ (-β) = x ^ (1 : ℝ) * x ^ (-β) := by rw [Real.rpow_one]
      _ = x ^ (1 + -β) := (Real.rpow_add hx 1 (-β)).symm
      _ = x ^ (1 - β) := by ring_nf
  have h2 : x ^ (1 - β) * x ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hx]
    ring_nf
    exact Real.rpow_zero x
  have hpos1 : 0 < x ^ (1 - β) := Real.rpow_pos_of_pos hx _
  constructor
  · intro h
    have hle : x ^ (1 - β) * R x ≤ C_pos := by
      rw [← h1]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hx (β - 1)).le
    have hswap : x ^ (β - 1) * (x ^ (1 - β) * R x) = R x := by
      calc
        x ^ (β - 1) * (x ^ (1 - β) * R x)
            = (x ^ (1 - β) * x ^ (β - 1)) * R x := by ring
        _ = 1 * R x := by rw [h2]
        _ = R x := one_mul _
    rw [hswap] at hmul
    linarith
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hpos1.le
    have hswap : x ^ (1 - β) * (C_pos * x ^ (β - 1)) = C_pos := by
      calc
        x ^ (1 - β) * (C_pos * x ^ (β - 1))
            = C_pos * (x ^ (1 - β) * x ^ (β - 1)) := by ring
        _ = C_pos * 1 := by rw [h2]
        _ = C_pos := mul_one _
    rw [hswap, ← h1] at hmul
    linarith

/-- **Astra Item 2 (absorbing `C_pos` into the printed unit-coefficient eventual form):**
If `R x ≤ C_pos * x^(β - 1)` for all `x > 1`, then for any strictly larger abscissa
`β' ∈ (β, 1)`, there is an explicit `X0 ≥ 2` such that `R x ≤ x^(β' - 1)` for all `x ≥ X0`.
*(Note: our proof of `lemma_46_1_nonvanishing_of_good_prime` below also handles `C_pos`
directly at `β` via the Mellin pole `C_pos / (s - β)` without weakening `β`.)* -/
theorem remainder_le_const_mul_to_eventually_unit_coeff {R : ℝ → ℝ} {β β' C_pos : ℝ}
    (hβ : β < β') (_hC : 0 ≤ C_pos)
    (hpos : ∀ x > (1 : ℝ), 0 ≤ (-1 : ℝ) * (x * R x) * x ^ (-β) + C_pos) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x → R x ≤ x ^ (β' - 1) := by
  let X0 : ℝ := max 2 ((max 1 C_pos) ^ (1 / (β' - β)))
  have hX0_ge2 : 2 ≤ X0 := le_max_left _ _
  have hC_le : C_pos ≤ X0 ^ (β' - β) := by
    have hdiff_pos : 0 < β' - β := sub_pos.mpr hβ
    have hpow_le : (max (1 : ℝ) C_pos) ^ (1 / (β' - β)) ≤ X0 := le_max_right _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow_le hdiff_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff_pos.ne', Real.rpow_one] at hpow
    exact (le_max_right (1 : ℝ) C_pos).trans hpow
  refine ⟨X0, hX0_ge2, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hRx : R x ≤ C_pos * x ^ (β - 1) :=
    (positivity_premise_iff_remainder_le (by linarith)).mp (hpos x hx1)
  have hexp : β - 1 < β' - 1 := by linarith
  have hdiff : (β' - 1) - (β - 1) = β' - β := by ring
  have hdom : C_pos ≤ X0 ^ ((β' - 1) - (β - 1)) := by simpa [hdiff] using hC_le
  exact hRx.trans (absorb_const_into_rpow hexp (by linarith) hx hdom)

/-! ### 3. Full Mellin Identity `(106)` on `1 < Re s` -/

/-- Measurability of Liu's concrete Legendre-twisted remainder `liuLegendreRemainder q0 d c`. -/
theorem liuLegendreRemainder_measurable (q0 d : ℕ) [Fact d.Prime] (c : ℝ) :
    Measurable (liuLegendreRemainder q0 d c) := by
  let term : ℕ → ℝ → ℝ := fun n x =>
    (Set.Ici (n : ℝ)).indicator (fun y => liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - y⁻¹)) x
  have hterm_meas : ∀ n : ℕ, Measurable (term n) := fun n =>
    (measurable_const.mul (measurable_const.sub measurable_id.inv)).indicator measurableSet_Ici
  let partialSum : ℕ → ℝ → ℝ := fun N x => ∑ n ∈ Finset.Icc 1 N, term n x
  have hpart_meas : ∀ N : ℕ, Measurable (partialSum N) := fun N =>
    Finset.measurable_sum _ fun n _ => hterm_meas n
  have hlim : ∀ x : ℝ, Tendsto (fun N => partialSum N x) atTop
      (𝓝 (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹))) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    refine eventually_atTop.mpr ⟨⌊x⌋₊ + 1, fun N hN => ?_⟩
    dsimp only [partialSum]
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Icc (⌊x⌋₊ + 1) N := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Icc (⌊x⌋₊ + 1) N) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlo : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, term n x =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnf : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
      have hfx_pos : 0 < ⌊x⌋₊ := lt_of_lt_of_le (by omega) hnf
      have hx0 : 0 ≤ x := by
        by_contra hx_neg
        have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hx_neg)
        omega
      have hnx : (n : ℝ) ≤ x := (by exact_mod_cast hnf : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx0)
      dsimp only [term]
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hnx)]
    have hhi : ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) N, term n x = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn_gt : ⌊x⌋₊ + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnot : ¬ ((n : ℝ) ≤ x) := by
        intro hle
        by_cases hx0 : 0 ≤ x
        · have hle' : n ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hle
          omega
        · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith
      dsimp only [term]
      rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr (lt_of_not_ge hnot))]
    rw [hlo, hhi, add_zero]
  have hsum_meas : Measurable (fun x : ℝ =>
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹)) :=
    measurable_of_tendsto_metrizable hpart_meas (tendsto_pi_nhds.mpr hlim)
  unfold liuLegendreRemainder liuRemainder
  exact (hsum_meas.sub (Real.measurable_log.div_const _)).sub measurable_const

private lemma integrableOn_one_add_log_sq_mul_rpow {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun x : ℝ => (1 + Real.log x) ^ 2 * x ^ (-a)) (Set.Ioi 1) := by
  let δ : ℝ := (a - 1) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hexp : 2 * δ - a < -1 := by dsimp [δ]; linarith
  have hdom : IntegrableOn (fun x : ℝ => (1 + δ⁻¹) ^ 2 * x ^ (2 * δ - a)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (((measurable_const.add Real.measurable_log).pow_const 2).mul
      (measurable_id.pow_const (-a))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have hlog_le : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ
    have h1_le : 1 ≤ x ^ δ := Real.one_le_rpow hx.le hδ.le
    have hbase : 1 + Real.log x ≤ (1 + δ⁻¹) * x ^ δ := by
      calc
        1 + Real.log x ≤ x ^ δ + x ^ δ * δ⁻¹ := by linarith [show x ^ δ / δ = x ^ δ * δ⁻¹ by ring]
        _ = (1 + δ⁻¹) * x ^ δ := by ring
    have hsq : (1 + Real.log x) ^ 2 ≤ ((1 + δ⁻¹) * x ^ δ) ^ 2 := by
      gcongr
    have hmul : (1 + Real.log x) ^ 2 * x ^ (-a) ≤ (1 + δ⁻¹) ^ 2 * x ^ (2 * δ - a) := by
      calc
        (1 + Real.log x) ^ 2 * x ^ (-a)
            ≤ ((1 + δ⁻¹) * x ^ δ) ^ 2 * x ^ (-a) :=
              mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hx0.le _)
        _ = (1 + δ⁻¹) ^ 2 * (x ^ δ * x ^ δ * x ^ (-a)) := by ring
        _ = (1 + δ⁻¹) ^ 2 * x ^ (δ + δ + -a) := by
              rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ = (1 + δ⁻¹) ^ 2 * x ^ (2 * δ - a) := by ring_nf
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _))]
    exact hmul

/-- Mellin transform of `log x` on `(1, ∞)` (`§46.1`, p. 547):
`∫ x in Set.Ioi 1, (log x : ℂ) * x^{-s} = (s - 1)⁻¹ ^ 2` for `1 < Re s`. -/
theorem mellin_log_Ioi_one {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (Real.log x : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi 1) ∧
    (∫ x in Set.Ioi (1 : ℝ), (Real.log x : ℂ) * (x : ℂ) ^ (-s)) = (s - 1)⁻¹ ^ 2 := by
  have hint : IntegrableOn (fun x : ℝ => (Real.log x : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi 1) := by
    refine (integrableOn_one_add_log_sq_mul_rpow hs).mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp Real.measurable_log).mul
        (Complex.measurable_ofReal.pow_const (-s))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hx0 : 0 < x := by linarith
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog0,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re]
      have h1 : Real.log x ≤ (1 + Real.log x) ^ 2 := by
        nlinarith [sq_nonneg (Real.log x)]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le _)
  refine ⟨hint, ?_⟩
  let s1 : ℂ := s - 1
  have hs1 : s1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [s1, Complex.sub_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  let F : ℝ → ℂ := fun x => -(x : ℂ) ^ (-s1) * ((Real.log x : ℂ) / s1 + 1 / s1 ^ 2)
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt F ((Real.log x : ℂ) * (x : ℂ) ^ (-s)) x := by
    intro x hx
    have hx1 : 1 ≤ x := hx
    have hx0 : 0 < x := by linarith
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hpow : HasDerivAt (fun y : ℝ => -(y : ℂ) ^ (-s1))
        (-((-s1) * (x : ℂ) ^ (-s1 - 1))) x :=
      (hasDerivAt_ofReal_cpow_const hx0.ne' (neg_ne_zero.mpr hs1)).neg
    have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ) / s1 + 1 / s1 ^ 2)
        ((x : ℂ)⁻¹ / s1) x := by
      have h1 : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) (x : ℂ)⁻¹ x := by
        simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log hx0.ne').ofReal_comp
      exact (h1.div_const s1).add_const (1 / s1 ^ 2)
    convert hpow.mul hlog using 1
    have hp1 : (x : ℂ) ^ (-s1 - 1) = (x : ℂ) ^ (-s) := by
      congr 1; dsimp [s1]; ring
    have hp2 : (x : ℂ) ^ (-s1) * (x : ℂ)⁻¹ = (x : ℂ) ^ (-s) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hxc]
      congr 1; dsimp [s1]; ring
    symm
    calc
      -((-s1) * (x : ℂ) ^ (-s1 - 1)) * ((Real.log x : ℂ) / s1 + 1 / s1 ^ 2) +
          -(x : ℂ) ^ (-s1) * ((x : ℂ)⁻¹ / s1)
          = s1 * ((Real.log x : ℂ) / s1 + 1 / s1 ^ 2) * (x : ℂ) ^ (-s) -
              ((x : ℂ) ^ (-s1) * (x : ℂ)⁻¹) / s1 := by
            rw [hp1]; ring
      _ = ((Real.log x : ℂ) + 1 / s1 - 1 / s1) * (x : ℂ) ^ (-s) := by
            rw [hp2]
            field_simp [hs1]
      _ = (Real.log x : ℂ) * (x : ℂ) ^ (-s) := by ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hs1_re : 0 < s1.re := by simp [s1]; linarith
    let δ : ℝ := s1.re / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hle : ∀ᶠ x : ℝ in atTop,
        ‖F x‖ ≤ (δ⁻¹ * ‖s1‖⁻¹ + ‖s1‖⁻¹ ^ 2) * x ^ (-δ) := by
      filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x (hx : 1 < x)
      have hx0 : 0 < x := by linarith
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
      have hlog_le : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ
      have h1_le : 1 ≤ x ^ δ := Real.one_le_rpow hx.le hδ.le
      have hnorm1 : ‖-(x : ℂ) ^ (-s1)‖ = x ^ (-s1.re) := by
        rw [norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re]
      have hnorm2 : ‖(Real.log x : ℂ) / s1 + 1 / s1 ^ 2‖ ≤
          (δ⁻¹ * ‖s1‖⁻¹ + ‖s1‖⁻¹ ^ 2) * x ^ δ := by
        calc
          ‖(Real.log x : ℂ) / s1 + 1 / s1 ^ 2‖
              ≤ ‖(Real.log x : ℂ) / s1‖ + ‖(1 : ℂ) / s1 ^ 2‖ := norm_add_le _ _
          _ = Real.log x * ‖s1‖⁻¹ + ‖s1‖⁻¹ ^ 2 := by
                rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog0,
                  norm_one, norm_pow, div_eq_mul_inv, div_eq_mul_inv, one_mul, ← inv_pow]
          _ ≤ (x ^ δ * δ⁻¹) * ‖s1‖⁻¹ + x ^ δ * ‖s1‖⁻¹ ^ 2 := by
                have hlog' : Real.log x ≤ x ^ δ * δ⁻¹ := by simpa [div_eq_mul_inv] using hlog_le
                nlinarith [norm_nonneg s1, inv_nonneg.mpr (norm_nonneg s1), sq_nonneg (‖s1‖⁻¹)]
          _ = (δ⁻¹ * ‖s1‖⁻¹ + ‖s1‖⁻¹ ^ 2) * x ^ δ := by ring
      calc
        ‖F x‖ = ‖-(x : ℂ) ^ (-s1)‖ * ‖(Real.log x : ℂ) / s1 + 1 / s1 ^ 2‖ := norm_mul _ _
        _ ≤ x ^ (-s1.re) * ((δ⁻¹ * ‖s1‖⁻¹ + ‖s1‖⁻¹ ^ 2) * x ^ δ) := by
              rw [hnorm1]
              exact mul_le_mul_of_nonneg_left hnorm2 (Real.rpow_nonneg hx0.le _)
        _ = (δ⁻¹ * ‖s1‖⁻¹ + ‖s1‖⁻¹ ^ 2) * (x ^ (-s1.re) * x ^ δ) := by ring
        _ = (δ⁻¹ * ‖s1‖⁻¹ + ‖s1‖⁻¹ ^ 2) * x ^ (-δ) := by
              rw [← Real.rpow_add hx0]
              congr 2
              dsimp [δ]; ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hle ?_
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop hδ).const_mul (δ⁻¹ * ‖s1‖⁻¹ + ‖s1‖⁻¹ ^ 2)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hF_lim
  rw [hI]
  have hF1 : F 1 = -(1 / s1 ^ 2) := by
    simp [F, Real.log_one]
  rw [hF1, zero_sub, neg_neg, one_div, inv_pow]

/-- Mellin transform of Liu's prime sum `∑_{n ≤ x} λ(n) (n⁻¹ - x⁻¹)` on `(1, ∞)`
(`§46.1`, p. 547): `∫ x in Set.Ioi 1, (∑_{n ≤ x} λ(n)(n⁻¹ - x⁻¹)) x^{-s} = L(λ, s) / (s(s - 1))`. -/
theorem mellin_prime_sum_Ioi_one (q0 d : ℕ) [Fact d.Prime] {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ =>
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) : ℝ) : ℂ) *
        (x : ℂ) ^ (-s)) (Set.Ioi 1) ∧
    (∫ x in Set.Ioi (1 : ℝ),
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) : ℝ) : ℂ) *
        (x : ℂ) ^ (-s)) =
      LSeries (fun n => (liuLegendreWeight q0 d n : ℂ)) s / (s * (s - 1)) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioi 1)
  have hchi : ∀ k : ℕ, |(legendreSym d (k : ℤ) : ℝ)| ≤ 1 := fun k =>
    abs_legendreSym_le_one d (k : ℤ)
  have hsum_meas : Measurable (fun x : ℝ =>
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) : ℝ) : ℂ) *
        (x : ℂ) ^ (-s)) := by
    have hrem := liuLegendreRemainder_measurable q0 d 0
    have h1 : Measurable (fun x : ℝ =>
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹)) := by
      have h_eq : (fun x : ℝ =>
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹)) =
          fun x => liuLegendreRemainder q0 d 0 x + Real.log x / (Nat.totient q0 : ℝ) := by
        ext x
        unfold liuLegendreRemainder liuRemainder liuLegendreWeight
        ring
      rw [h_eq]
      exact hrem.add (Real.measurable_log.div_const _)
    exact (Complex.measurable_ofReal.comp h1).mul (Complex.measurable_ofReal.pow_const (-s))
  have hint : IntegrableOn (fun x : ℝ =>
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) : ℝ) : ℂ) *
        (x : ℂ) ^ (-s)) (Set.Ioi 1) := by
    refine ((integrableOn_one_add_log_sq_mul_rpow hs).const_mul 2).mono'
      hsum_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) := by
      refine Finset.sum_nonneg fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnf : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
      have hnx : (n : ℝ) ≤ x := (by exact_mod_cast hnf : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx0.le)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact mul_nonneg (liuLambda_nonneg hchi n) (sub_nonneg.mpr (inv_anti₀ hn_pos hnx))
    have hsum_le : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) ≤
        2 * Real.log x * (1 + Real.log x) := by
      have hterm_le : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
          liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) ≤ 2 * Real.log x * (n : ℝ)⁻¹ := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnf : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
        have hnx : (n : ℝ) ≤ x := (by exact_mod_cast hnf : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx0.le)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hdiff_le : (n : ℝ)⁻¹ - x⁻¹ ≤ (n : ℝ)⁻¹ := sub_le_self _ (inv_nonneg.mpr hx0.le)
        have hlam_le : liuLegendreWeight q0 d n ≤ 2 * Real.log x := by
          calc
            liuLegendreWeight q0 d n ≤ 2 * ArithmeticFunction.vonMangoldt n :=
              liuLambda_le_two_vonMangoldt hchi n
            _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (by norm_num)
            _ ≤ 2 * Real.log x := mul_le_mul_of_nonneg_left (Real.log_le_log hn_pos hnx) (by norm_num)
        have hdiff_nonneg : 0 ≤ (n : ℝ)⁻¹ - x⁻¹ := sub_nonneg.mpr (inv_anti₀ hn_pos hnx)
        calc
          liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹)
              ≤ (2 * Real.log x) * ((n : ℝ)⁻¹ - x⁻¹) := mul_le_mul_of_nonneg_right hlam_le hdiff_nonneg
          _ ≤ (2 * Real.log x) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hdiff_le (by linarith)
      calc
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹)
            ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 2 * Real.log x * (n : ℝ)⁻¹ := Finset.sum_le_sum hterm_le
        _ = 2 * Real.log x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ := by rw [← Finset.mul_sum]
        _ = 2 * Real.log x * ((harmonic ⌊x⌋₊ : ℚ) : ℝ) := by
              rw [harmonic_eq_sum_Icc]
              push_cast
              rfl
        _ ≤ 2 * Real.log x * (1 + Real.log x) :=
              mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log x hx.le) (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re]
    have hlog_le : Real.log x * (1 + Real.log x) ≤ (1 + Real.log x) ^ 2 := by
      have : 0 ≤ 1 + Real.log x := by linarith
      nlinarith
    calc
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹)) * x ^ (-s.re)
          ≤ (2 * Real.log x * (1 + Real.log x)) * x ^ (-s.re) :=
            mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg hx0.le _)
      _ = 2 * (Real.log x * (1 + Real.log x) * x ^ (-s.re)) := by ring
      _ ≤ 2 * ((1 + Real.log x) ^ 2 * x ^ (-s.re)) := by
            gcongr

  refine ⟨hint, ?_⟩
  let termFn : ℕ → ℝ → ℂ := fun n x =>
    if (n : ℝ) < x then
      (liuLegendreWeight q0 d n : ℂ) * (((n : ℝ)⁻¹ - x⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ (-s)
    else 0
  have hterm_zero01 : ∀ n : ℕ, n ≤ 1 → termFn n = 0 := by
    intro n hn
    ext x
    dsimp only [termFn]
    have hlam0 : liuLegendreWeight q0 d n = 0 := by
      unfold liuLegendreWeight liuLambda
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp
    simp [hlam0]
  have hterm_ind : ∀ n : ℕ, 2 ≤ n →
      EqOn (termFn n)
        ((Set.Ioi (n : ℝ)).indicator (fun x =>
          (liuLegendreWeight q0 d n : ℂ) * (((n : ℝ)⁻¹ - x⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ (-s)))
        (Set.Ioi 1) := by
    intro n _ x _
    dsimp only [termFn]
    by_cases hnx : (n : ℝ) < x
    · simp [Set.mem_Ioi.mpr hnx, hnx]
    · simp [Set.notMem_Ioi.mpr (not_lt.mp hnx), hnx]
  have hterm_int : ∀ n : ℕ, Integrable (termFn n) μ := by
    intro n
    by_cases hn : n ≤ 1
    · rw [hterm_zero01 n hn]; exact integrable_zero _ _ _
    · have hn2 : 2 ≤ n := by omega
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hq1 : (-s).re < -1 := by simp; linarith
      have hq2 : (-(s + 1)).re < -1 := by simp; linarith
      have hint1 : IntegrableOn (fun x : ℝ => ((n : ℝ)⁻¹ : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi (n : ℝ)) :=
        (integrableOn_Ioi_cpow_of_lt hq1 hn_pos).const_mul _
      have hint2 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Set.Ioi (n : ℝ)) :=
        integrableOn_Ioi_cpow_of_lt hq2 hn_pos
      have hsub : IntegrableOn (fun x : ℝ =>
          (liuLegendreWeight q0 d n : ℂ) * ((((n : ℝ)⁻¹ - x⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ (-s)))
          (Set.Ioi (n : ℝ)) := by
        refine Integrable.congr ((hint1.sub hint2).const_mul (liuLegendreWeight q0 d n : ℂ))
          ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : (n : ℝ) < x) => ?_)
        have hx0 : 0 < x := lt_trans hn_pos hx
        have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
        have hxpow : (x : ℂ)⁻¹ * (x : ℂ) ^ (-s) = (x : ℂ) ^ (-(s + 1)) := by
          rw [show -(s + 1) = (-1 : ℂ) + (-s) by ring, Complex.cpow_add _ _ hxc,
            Complex.cpow_neg_one]
        dsimp only [Pi.sub_apply]
        push_cast
        rw [sub_mul, hxpow]
      have hsub_ind : Integrable ((Set.Ioi (n : ℝ)).indicator (fun x =>
          (liuLegendreWeight q0 d n : ℂ) * (((n : ℝ)⁻¹ - x⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ (-s))) μ := by
        rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hn1]
        exact hsub.congr_fun (fun _ _ => (mul_assoc _ _ _).symm) measurableSet_Ioi
      exact hsub_ind.congr (Filter.EventuallyEq.symm ((ae_restrict_mem measurableSet_Ioi).mono
        fun x hx => hterm_ind n hn2 hx))
  have hterm_val : ∀ n : ℕ, ∫ x, termFn n x ∂μ =
      (liuLegendreWeight q0 d n : ℂ) * ((n : ℂ) ^ (-s) / (s * (s - 1))) := by
    intro n
    by_cases hn : n ≤ 1
    · rw [hterm_zero01 n hn]
      have hlam0 : liuLegendreWeight q0 d n = 0 := by
        unfold liuLegendreWeight liuLambda
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp
      simp [hlam0]
    · have hn2 : 2 ≤ n := by omega
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hterm_ind n hn2 hx),
        integral_indicator measurableSet_Ioi]
      rw [Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hn1]
      simp_rw [mul_assoc, integral_const_mul]
      rw [BaiyingLiu.OneSidedMellinBridge.riesz_mellin_kernel_integral hn_pos hs]
      simp only [Complex.ofReal_natCast]
  have hterm_norm : ∀ n : ℕ, ∫ x, ‖termFn n x‖ ∂μ =
      liuLegendreWeight q0 d n * ((n : ℝ) ^ (-s.re) / (s.re * (s.re - 1))) := by
    intro n
    by_cases hn : n ≤ 1
    · rw [hterm_zero01 n hn]
      have hlam0 : liuLegendreWeight q0 d n = 0 := by
        unfold liuLegendreWeight liuLambda
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp
      simp [hlam0]
    · have hn2 : 2 ≤ n := by omega
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hs_re : 1 < (s.re : ℂ).re := by simpa using hs
      have hker := BaiyingLiu.OneSidedMellinBridge.riesz_mellin_kernel_integral hn_pos hs_re
      have hker_re : (∫ x in Set.Ioi (n : ℝ), ((n : ℝ)⁻¹ - x⁻¹) * x ^ (-s.re)) =
          (n : ℝ) ^ (-s.re) / (s.re * (s.re - 1)) := by
        have h_c : (∫ x in Set.Ioi (n : ℝ), ((((n : ℝ)⁻¹ - x⁻¹) * x ^ (-s.re) : ℝ) : ℂ)) =
            (((n : ℝ) ^ (-s.re) / (s.re * (s.re - 1)) : ℝ) : ℂ) := by
          calc
            (∫ x in Set.Ioi (n : ℝ), ((((n : ℝ)⁻¹ - x⁻¹) * x ^ (-s.re) : ℝ) : ℂ))
                = ∫ x in Set.Ioi (n : ℝ), ((((n : ℝ)⁻¹ - x⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ (-(s.re : ℂ))) := by
                    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
                    have hx0 : 0 < x := lt_trans hn_pos hx
                    push_cast
                    rw [Complex.ofReal_cpow hx0.le, Complex.ofReal_neg]
            _ = ((n : ℝ) : ℂ) ^ (-(s.re : ℂ)) / ((s.re : ℂ) * ((s.re : ℂ) - 1)) := hker
            _ = (((n : ℝ) ^ (-s.re) / (s.re * (s.re - 1)) : ℝ) : ℂ) := by
                  push_cast
                  rw [Complex.ofReal_cpow hn_pos.le, Complex.ofReal_neg, Complex.ofReal_natCast]
        rw [integral_complex_ofReal] at h_c
        exact Complex.ofReal_injective h_c
      have hnorm_ae : (fun x : ℝ => ‖termFn n x‖) =ᵐ[μ]
          ((Set.Ioi (n : ℝ)).indicator fun x =>
            liuLegendreWeight q0 d n * (((n : ℝ)⁻¹ - x⁻¹) * x ^ (-s.re))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [hterm_ind n hn2 hx]
        by_cases hnx : (n : ℝ) < x
        · have hx0 : 0 < x := lt_trans hn_pos hnx
          have hdiff : 0 ≤ (n : ℝ)⁻¹ - x⁻¹ := sub_nonneg.mpr (inv_anti₀ hn_pos hnx.le)
          have hwt_nn : 0 ≤ liuLegendreWeight q0 d n := liuLambda_nonneg hchi n
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hnx),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hnx), norm_mul, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hwt_nn,
            Complex.norm_real, Real.norm_of_nonneg hdiff,
            Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re, mul_assoc]
        · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hnx)),
            Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hnx)), norm_zero]
      rw [integral_congr_ae hnorm_ae, integral_indicator measurableSet_Ioi]
      dsimp only [μ]
      rw [Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hn1,
        integral_const_mul, hker_re]
  have hnorm_sum : Summable (fun n : ℕ => ∫ x, ‖termFn n x‖ ∂μ) := by
    simp_rw [hterm_norm]
    have hpos : ∀ n : ℕ, 0 ≤ liuLegendreWeight q0 d n * ((n : ℝ) ^ (-s.re) / (s.re * (s.re - 1))) :=
      fun n => mul_nonneg (liuLambda_nonneg hchi n)
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity))
    have hbd : Summable (fun n : ℕ =>
        (2 / (s.re * (s.re - 1))) *
          ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left _
    refine Summable.of_nonneg_of_le hpos (fun n => ?_) hbd
    by_cases hn : n = 0
    · subst hn; simp [liuLegendreWeight, liuLambda]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hterm_norm' : ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ =
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) := by
        rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          div_eq_mul_inv, Real.rpow_neg hn_pos.le]
      rw [hterm_norm']
      have hden : 0 < s.re * (s.re - 1) := by nlinarith
      have h2 := liuLambda_le_two_vonMangoldt (q0 := q0) hchi n
      calc
        liuLegendreWeight q0 d n * ((n : ℝ) ^ (-s.re) / (s.re * (s.re - 1)))
            ≤ (2 * ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-s.re) / (s.re * (s.re - 1))) :=
              mul_le_mul_of_nonneg_right h2 (div_nonneg (Real.rpow_nonneg hn_pos.le _) hden.le)
        _ = 2 / (s.re * (s.re - 1)) * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re)) := by
              ring
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hnorm_sum
  have hpt : Set.EqOn (fun x : ℝ => ∑' n : ℕ, termFn n x)
      (fun x : ℝ =>
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) : ℝ) : ℂ) *
          (x : ℂ) ^ (-s)) (Set.Ioi 1) := by
    intro x (hx : 1 < x)
    have hx0 : 0 < x := by linarith
    have hsup : ∀ n : ℕ, n ∉ Finset.range (⌊x⌋₊ + 1) → termFn n x = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hnot : ¬ ((n : ℝ) < x) := by
        intro hlt
        have hfl : n ≤ ⌊x⌋₊ := Nat.le_floor hlt.le
        omega
      dsimp only [termFn]
      simp [hnot]
    dsimp only
    rw [tsum_eq_sum hsup]
    have hsplit : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), hterm_zero01 0 (by norm_num), Pi.zero_apply, zero_add]
    have hterm_eq : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        termFn n x =
          ((liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) : ℝ) : ℂ) * (x : ℂ) ^ (-s) := by
      intro n hn
      have hnf : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
      have hnx : (n : ℝ) ≤ x := (by exact_mod_cast hnf : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx0.le)
      rcases eq_or_lt_of_le hnx with heq | hlt
      · dsimp only [termFn]
        simp [heq]
      · dsimp only [termFn]
        simp [hlt]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
    push_cast
    rfl
  rw [← integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hpt), ← htsum]
  simp_rw [hterm_val, div_eq_mul_inv, ← mul_assoc, tsum_mul_right]
  congr 1
  rw [LSeries]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [liuLegendreWeight, liuLambda]
  · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_neg]

/-- Numerator of Liu's `(106)` (`p. 547`): `D(s) - 1 - s * (D(1) - 1)`. -/
def liuNum (q0 d : ℕ) [NeZero q0] [Fact d.Prime] (s : ℂ) : ℂ :=
  liuD q0 d s - 1 - s * (liuD q0 d 1 - 1)

lemma liuNum_one (q0 d : ℕ) [NeZero q0] [Fact d.Prime] : liuNum q0 d 1 = 0 := by
  simp only [liuNum, one_mul, sub_self]

/-- Regularized Mellin transform `(106)` (`p. 547`) with its removable singularity at
`s = 1` resolved explicitly via `dslope`:
`liuMR_reg q0 d s = dslope (liuNum q0 d) 1 s / (φ(q0) * s)`. -/
def liuMR_reg (q0 d : ℕ) [NeZero q0] [Fact d.Prime] (s : ℂ) : ℂ :=
  dslope (liuNum q0 d) 1 s / ((Nat.totient q0 : ℂ) * s)

lemma liuMR_reg_of_ne_one (q0 d : ℕ) [NeZero q0] [Fact d.Prime] {s : ℂ} (hs1 : s ≠ 1) :
    liuMR_reg q0 d s =
      (liuD q0 d s - 1 - s * (liuD q0 d 1 - 1)) /
        ((Nat.totient q0 : ℂ) * s * (s - 1)) := by
  unfold liuMR_reg
  rw [dslope_of_ne _ hs1, slope_def_field, liuNum_one, sub_zero]
  change liuNum q0 d s / (s - 1) / ((Nat.totient q0 : ℂ) * s) = _
  rw [div_div, mul_comm ((Nat.totient q0 : ℂ) * s) (s - 1), ← mul_assoc]
  rfl

lemma analyticAt_dslope_one {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s)
    (hf1 : AnalyticAt ℂ f 1) :
    AnalyticAt ℂ (dslope f 1) s := by
  by_cases hs1 : s = 1
  · subst s
    obtain ⟨p, hp⟩ := hf1
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have h_eq : dslope f 1 =ᶠ[𝓝 s] fun z => (f z - f 1) / (z - 1) := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      rw [dslope_of_ne _ hz, slope_def_field]
    have ha : AnalyticAt ℂ (fun z => (f z - f 1) / (z - 1)) s :=
      (hf.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs1)
    exact ha.congr h_eq.symm

lemma analyticAt_liuNum (q0 d : ℕ) [NeZero q0] [Fact d.Prime] (hd2 : d ≠ 2)
    (hcop : Nat.Coprime d q0) {s : ℂ}
    (htwist : ∀ χ : DirichletCharacter ℂ q0,
      let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
      DirichletCharacter.LFunction (twistChar q0 d χ) s ≠ 0)
    (huntwist : ∀ χ : DirichletCharacter ℂ q0, liuF χ s ≠ 0) :
    AnalyticAt ℂ (liuNum q0 d) s := by
  unfold liuNum
  exact ((analyticAt_liuD q0 d hd2 hcop htwist huntwist).sub analyticAt_const).sub
    (analyticAt_id.mul analyticAt_const)

lemma analyticAt_liuMR_reg (q0 d : ℕ) [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) {s : ℂ} (hs0 : s ≠ 0)
    (htwist : ∀ χ : DirichletCharacter ℂ q0,
      let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
      DirichletCharacter.LFunction (twistChar q0 d χ) s ≠ 0)
    (huntwist : ∀ χ : DirichletCharacter ℂ q0, liuF χ s ≠ 0) :
    AnalyticAt ℂ (liuMR_reg q0 d) s := by
  have htw1 : ∀ χ : DirichletCharacter ℂ q0,
      let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
      DirichletCharacter.LFunction (twistChar q0 d χ) 1 ≠ 0 := fun χ => by
    dsimp only
    have _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
    exact DirichletCharacter.LFunction_apply_one_ne_zero (twistChar_ne_one hd2 hcop χ)
  have hu1 : ∀ χ : DirichletCharacter ℂ q0, liuF χ 1 ≠ 0 := fun χ =>
    liuF_ne_zero_of_one_le_re χ (by norm_num)
  have hnum_s := analyticAt_liuNum q0 d hd2 hcop htwist huntwist
  have hnum_1 := analyticAt_liuNum q0 d hd2 hcop htw1 hu1
  have hphi : (Nat.totient q0 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q0)).ne'
  unfold liuMR_reg
  exact (analyticAt_dslope_one hnum_s hnum_1).div (analyticAt_const.mul analyticAt_id)
    (mul_ne_zero hphi hs0)

/-- **Full Mellin identity (`(106)`, p. 547):** For `1 < Re s`, using Liu's normalized
constant `c = liuCSub q0 d = ((D(1) - 1) / φ(q0)).re`,
`∫ x in Set.Ioi 1, R_{d,q0}(x) x^{-s} dx = liuMR_reg q0 d s`. -/
theorem liu_eq_106_mellin_identity {q0 d : ℕ} (hq2 : 2 ≤ q0) [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ =>
      (liuLegendreRemainder q0 d (liuCSub q0 d) x : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi 1) ∧
    (∫ x in Set.Ioi (1 : ℝ),
      (liuLegendreRemainder q0 d (liuCSub q0 d) x : ℂ) * (x : ℂ) ^ (-s)) =
      liuMR_reg q0 d s := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hs_ne1 : s ≠ 1 := fun h => hs1 (sub_eq_zero.mpr h)
  have hphi : (Nat.totient q0 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  obtain ⟨hint_sum, hval_sum⟩ := mellin_prime_sum_Ioi_one q0 d hs
  obtain ⟨hint_log, hval_log⟩ := mellin_log_Ioi_one hs
  have hq : (-s).re < -1 := by simp; linarith
  have hint_const : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hq zero_lt_one
  have hval_const := mellin_const_Ioi_one hs
  have hsplit_fn : (fun x : ℝ =>
      (liuLegendreRemainder q0 d (liuCSub q0 d) x : ℂ) * (x : ℂ) ^ (-s)) =
      fun x : ℝ =>
        (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) : ℝ) : ℂ) *
            (x : ℂ) ^ (-s)) -
          (Nat.totient q0 : ℂ)⁻¹ * ((Real.log x : ℂ) * (x : ℂ) ^ (-s)) -
          ((liuCSub q0 d : ℝ) : ℂ) * (x : ℂ) ^ (-s) := by
    ext x
    unfold liuLegendreRemainder liuRemainder liuLegendreWeight
    push_cast
    ring
  have hint_rem : IntegrableOn (fun x : ℝ =>
      (liuLegendreRemainder q0 d (liuCSub q0 d) x : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi 1) := by
    rw [hsplit_fn]
    exact (hint_sum.sub (hint_log.const_mul _)).sub (hint_const.const_mul _)
  refine ⟨hint_rem, ?_⟩
  have hint_sub : IntegrableOn (fun x : ℝ =>
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liuLegendreWeight q0 d n * ((n : ℝ)⁻¹ - x⁻¹) : ℝ) : ℂ) *
        (x : ℂ) ^ (-s) -
      (Nat.totient q0 : ℂ)⁻¹ * ((Real.log x : ℂ) * (x : ℂ) ^ (-s))) (Set.Ioi 1) :=
    hint_sum.sub (hint_log.const_mul _)
  rw [hsplit_fn, integral_sub hint_sub (hint_const.const_mul _),
    integral_sub hint_sum (hint_log.const_mul _), integral_const_mul, integral_const_mul,
    hval_sum, hval_log, hval_const]
  rw [liu_dirichlet_series_identity hq2 hd2 hcop hs, liuCSub_complex_eq hq2 hd2 hcop,
    liuMR_reg_of_ne_one q0 d hs_ne1]
  have hid := liu_eq_106_algebraic_identity (φ := (Nat.totient q0 : ℂ)) (s := s)
    (D_s := liuD q0 d s) (D_1 := liuD q0 d 1) hphi hs0 hs1
  calc
    (liuD q0 d s + (s - 1)⁻¹) / (Nat.totient q0 : ℂ) / (s * (s - 1)) -
        (Nat.totient q0 : ℂ)⁻¹ * (s - 1)⁻¹ ^ 2 -
        (liuD q0 d 1 - 1) / (Nat.totient q0 : ℂ) * (s - 1)⁻¹
        = (liuD q0 d s + (s - 1)⁻¹) / ((Nat.totient q0 : ℂ) * s * (s - 1)) -
            1 / ((Nat.totient q0 : ℂ) * (s - 1) ^ 2) -
            ((liuD q0 d 1 - 1) / (Nat.totient q0 : ℂ)) / (s - 1) := by
          field_simp [hphi, hs0, hs1]
    _ = (liuD q0 d s - 1 - s * (liuD q0 d 1 - 1)) / ((Nat.totient q0 : ℂ) * s * (s - 1)) := hid

/-! ### 4. Full Closure of `Lemma 46.1` (`pp. 546–547`) -/

private lemma measurable_pos_density (q0 d : ℕ) [Fact d.Prime] (β C_pos c a : ℝ) :
    Measurable (fun x : ℝ =>
      if 1 < x then max 0 (C_pos * x ^ (β - 1) - liuLegendreRemainder q0 d c x) * x ^ (-a) else 0) :=
  Measurable.ite (measurableSet_Ioi)
    ((measurable_const.max ((measurable_const.mul (measurable_id.pow_const (β - 1))).sub
      (liuLegendreRemainder_measurable q0 d c))).mul (measurable_id.pow_const (-a)))
    measurable_const

private lemma pos_density_nonneg (q0 d : ℕ) [Fact d.Prime] (β C_pos c a x : ℝ) :
    0 ≤ (if 1 < x then max 0 (C_pos * x ^ (β - 1) - liuLegendreRemainder q0 d c x) * x ^ (-a) else 0) := by
  split_ifs with hx
  · exact mul_nonneg (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

private lemma pos_density_euler_data {q0 d : ℕ} (hq2 : 2 ≤ q0) [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) {β C_pos a : ℝ}
    (hβ_lt : β < 1) (ha_ge : β ≤ a)
    (hpos : ∀ x > (1 : ℝ),
      0 ≤ (-1 : ℝ) * (x * liuLegendreRemainder q0 d (liuCSub q0 d) x) * x ^ (-β) + C_pos)
    {s : ℂ} (hs : 1 < (s + (a : ℂ)).re) :
    let f : ℝ → ℝ := fun x =>
      if 1 < x then max 0 (C_pos * x ^ (β - 1) - liuLegendreRemainder q0 d (liuCSub q0 d) x) * x ^ (-a)
      else 0
    let Y : ℝ → ℝ := fun x => max 0 (Real.log x)
    let μ : Measure ℝ := volume.restrict (Set.Ioi 1)
    Integrable (fun x => (f x : ℂ) * Complex.exp (-s * (Y x : ℂ))) μ ∧
    RHConnections.PositiveLaplace.complexLaplace f Y μ s =
      (C_pos : ℂ) / (s + (a : ℂ) - (β : ℂ)) - liuMR_reg q0 d (s + (a : ℂ)) := by
  intro f Y μ
  have hsa_gt : 1 < (s + (a : ℂ)).re := hs
  have h1 := liu_eq_106_mellin_identity hq2 hd2 hcop hsa_gt
  have hexp_lt : (-(s + (a : ℂ) + (1 - (β : ℂ)))).re < -1 := by
    have hs' : 1 < s.re + a := by simpa using hs
    simp only [Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hint_pow : IntegrableOn (fun x : ℝ => (C_pos : ℂ) * (x : ℂ) ^ (-(s + (a : ℂ) + (1 - (β : ℂ)))))
      (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hexp_lt zero_lt_one).const_mul _
  have hae : (fun x : ℝ => (f x : ℂ) * Complex.exp (-s * (Y x : ℂ))) =ᵐ[μ]
      fun x : ℝ =>
        (C_pos : ℂ) * (x : ℂ) ^ (-(s + (a : ℂ) + (1 - (β : ℂ)))) -
          (liuLegendreRemainder q0 d (liuCSub q0 d) x : ℂ) * (x : ℂ) ^ (-(s + (a : ℂ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := by linarith
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hle := (positivity_premise_iff_remainder_le hx0).mp (hpos x hx)
    have hdiff_nn : 0 ≤ C_pos * x ^ (β - 1) - liuLegendreRemainder q0 d (liuCSub q0 d) x := by linarith
    have hf_val : f x = (C_pos * x ^ (β - 1) - liuLegendreRemainder q0 d (liuCSub q0 d) x) * x ^ (-a) := by
      dsimp only [f]
      simp [hx, max_eq_right hdiff_nn]
    have hY_val : Complex.exp (-s * (Y x : ℂ)) = (x : ℂ) ^ (-s) := by
      dsimp only [Y]
      rw [max_eq_right (Real.log_nonneg hx.le), Complex.ofReal_log hx0.le,
        Complex.cpow_def_of_ne_zero hxc, mul_comm]
    rw [hf_val, hY_val]
    push_cast
    rw [Complex.ofReal_cpow hx0.le, Complex.ofReal_cpow hx0.le, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_neg]
    have h1 : (x : ℂ) ^ (-a : ℂ) * (x : ℂ) ^ (-s) = (x : ℂ) ^ (-(s + (a : ℂ))) := by
      rw [← Complex.cpow_add _ _ hxc]
      congr 1; ring
    have h2 : (x : ℂ) ^ ((β : ℂ) - 1) * (x : ℂ) ^ (-(s + (a : ℂ))) =
        (x : ℂ) ^ (-(s + (a : ℂ) + (1 - (β : ℂ)))) := by
      rw [← Complex.cpow_add _ _ hxc]
      congr 1; ring
    calc
      (((C_pos : ℂ) * (x : ℂ) ^ ((β : ℂ) - 1) -
          (liuLegendreRemainder q0 d (liuCSub q0 d) x : ℂ)) * (x : ℂ) ^ (-a : ℂ)) * (x : ℂ) ^ (-s)
          = ((C_pos : ℂ) * (x : ℂ) ^ ((β : ℂ) - 1) -
              (liuLegendreRemainder q0 d (liuCSub q0 d) x : ℂ)) *
              ((x : ℂ) ^ (-a : ℂ) * (x : ℂ) ^ (-s)) := by ring
      _ = (C_pos : ℂ) * ((x : ℂ) ^ ((β : ℂ) - 1) * (x : ℂ) ^ (-(s + (a : ℂ)))) -
            (liuLegendreRemainder q0 d (liuCSub q0 d) x : ℂ) * (x : ℂ) ^ (-(s + (a : ℂ))) := by
            rw [h1]; ring
      _ = _ := by rw [h2]
  have hint_diff : Integrable (fun x : ℝ =>
      (C_pos : ℂ) * (x : ℂ) ^ (-(s + (a : ℂ) + (1 - (β : ℂ)))) -
        (liuLegendreRemainder q0 d (liuCSub q0 d) x : ℂ) * (x : ℂ) ^ (-(s + (a : ℂ)))) μ :=
    hint_pow.sub h1.1
  refine ⟨hint_diff.congr hae.symm, ?_⟩
  dsimp only [RHConnections.PositiveLaplace.complexLaplace]
  rw [integral_congr_ae hae, integral_sub hint_pow h1.1, integral_const_mul, h1.2,
    integral_Ioi_cpow_of_lt hexp_lt zero_lt_one]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  have hden : s + (a : ℂ) - (β : ℂ) ≠ 0 := by
    have hs' : 1 < s.re + a := by simpa using hs
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hh
    linarith
  have hpow_eq : -(s + (a : ℂ) + (1 - (β : ℂ))) + 1 = -(s + (a : ℂ) - (β : ℂ)) := by ring
  have _ := ha_ge
  have _ := hβ_lt
  rw [hpow_eq, div_neg, neg_div, neg_neg, mul_div_assoc', mul_one]

private lemma analyticAt_liuUntwistedProd_factor (q0 : ℕ) [NeZero q0] (s : ℂ) :
    AnalyticAt ℂ (liuUntwistedProd q0) s :=
  (differentiable_liuUntwistedProd q0).analyticAt s

private lemma real_laplace_eq_re (f Y : ℝ → ℝ) (μ : Measure ℝ) (b : ℝ) :
    (RHConnections.PositiveLaplace.complexLaplace f Y μ (b : ℂ)).re =
      RHConnections.PositiveLaplace.laplace f Y μ b := by
  dsimp only [RHConnections.PositiveLaplace.complexLaplace, RHConnections.PositiveLaplace.laplace]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    integral_complex_ofReal, Complex.ofReal_re]

/-- **Real-zero exclusion (`Lemma 46.1`, p. 547):** A good prime `d ∉ BadTwistBox`
and one-sided positivity exclude every real zero of `∏_{χ mod q0} F_χ(s)` in `(β, ∞)`. -/
theorem lemma_46_1_no_real_zero_of_good_prime {q0 d0 d : ℕ} (hmod : LiuModulusHyp q0 d0)
    [NeZero q0] (β H0 : ℝ) (hβ_gt : 1 / 2 < β) (hβ_lt : β < 1) (_hH0 : 0 < H0)
    (hdP : d ∈ LiuPrimeClass q0 d0) (hdB : d ∉ BadTwistBox q0 d0 β H0)
    (C_pos : ℝ) (_hC_pos : 0 ≤ C_pos)
    (hpos : ∀ x > (1 : ℝ),
      let _ : Fact d.Prime := ⟨hdP.1⟩
      0 ≤ (-1 : ℝ) * (x * liuLegendreRemainder q0 d (liuCSub q0 d) x) * x ^ (-β) + C_pos) :
    ∀ b : ℝ, β < b → liuUntwistedProd q0 (b : ℂ) ≠ 0 := by
  have _ : Fact d.Prime := ⟨hdP.1⟩
  have hq2 : 2 ≤ q0 := liuModulusHyp_two_le hmod
  have hd2 : d ≠ 2 := by have := liuPrimeClass_mod_eight hmod hdP; omega
  have hcop : Nat.Coprime d q0 := liuPrimeClass_coprime hmod hdP
  have hphi_pos : (0 : ℝ) < (Nat.totient q0 : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphi_c : (Nat.totient q0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hphi_pos.ne'
  by_contra! h_ex
  obtain ⟨b₀, hb₀_gt, hb₀_zero⟩ := h_ex
  let Z : Set ℝ := {b : ℝ | β < b ∧ liuUntwistedProd q0 (b : ℂ) = 0}
  have hZ_ne : Z.Nonempty := ⟨b₀, hb₀_gt, hb₀_zero⟩
  have hZ_bdd : BddAbove Z := by
    refine ⟨1, fun b hb => ?_⟩
    by_contra! hb1
    have hre : 1 ≤ (b : ℂ).re := by simp [hb1.le]
    exact liuUntwistedProd_ne_zero_of_one_le_re q0 hre hb.2
  let a : ℝ := sSup Z
  have ha_ge_b₀ : b₀ ≤ a := le_csSup hZ_bdd ⟨hb₀_gt, hb₀_zero⟩
  have ha_gt_β : β < a := lt_of_lt_of_le hb₀_gt ha_ge_b₀
  have ha_pos : 0 < a := by linarith
  have ha_le_1 : a ≤ 1 := csSup_le hZ_ne fun b hb => by
    by_contra! hb1
    have hre : 1 ≤ (b : ℂ).re := by simp [hb1.le]
    exact liuUntwistedProd_ne_zero_of_one_le_re q0 hre hb.2
  have ha_clos : a ∈ closure Z := csSup_mem_closure hZ_ne hZ_bdd
  have hcont_prod : Continuous (fun b : ℝ => liuUntwistedProd q0 (b : ℂ)) :=
    (differentiable_liuUntwistedProd q0).continuous.comp Complex.continuous_ofReal
  have ha_zero : liuUntwistedProd q0 (a : ℂ) = 0 := by
    have hcl : Z ⊆ {b : ℝ | liuUntwistedProd q0 (b : ℂ) = 0} := fun b hb => hb.2
    have hclosed : IsClosed {b : ℝ | liuUntwistedProd q0 (b : ℂ) = 0} :=
      isClosed_singleton.preimage hcont_prod
    exact hclosed.closure_subset_iff.mpr hcl ha_clos
  have ha_lt_1 : a < 1 := lt_of_le_of_ne ha_le_1 fun h1 =>
    liuUntwistedProd_ne_zero_of_one_le_re q0 (by simp) (h1 ▸ ha_zero)
  have ha_right_nz : ∀ b : ℝ, a < b → liuUntwistedProd q0 (b : ℂ) ≠ 0 := fun b hb =>
    fun hz => notMem_of_csSup_lt hb hZ_bdd ⟨lt_trans ha_gt_β hb, hz⟩
  let f : ℝ → ℝ := fun x =>
    if 1 < x then max 0 (C_pos * x ^ (β - 1) - liuLegendreRemainder q0 d (liuCSub q0 d) x) * x ^ (-a)
    else 0
  let Y : ℝ → ℝ := fun x => max 0 (Real.log x)
  let μ : Measure ℝ := volume.restrict (Set.Ioi 1)
  have hf_meas : Measurable f := measurable_pos_density q0 d β C_pos (liuCSub q0 d) a
  have hY_meas : Measurable Y := measurable_const.max Real.measurable_log
  have hf0 : ∀ x, 0 ≤ f x := pos_density_nonneg q0 d β C_pos (liuCSub q0 d) a
  have hY0 : ∀ x, 0 ≤ Y x := fun _ => le_max_left _ _
  let H : ℂ → ℂ := fun z => (C_pos : ℂ) / (z + (a : ℂ) - (β : ℂ)) - liuMR_reg q0 d (z + (a : ℂ))
  let F : ℝ → ℝ := fun t => (H (t : ℂ)).re
  have htw_pos : ∀ t : ℝ, 0 < t → ∀ χ : DirichletCharacter ℂ q0,
      let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hdP.1.ne_zero⟩
      DirichletCharacter.LFunction (twistChar q0 d χ) ((t + a : ℝ) : ℂ) ≠ 0 := by
    intro t ht χ
    dsimp only
    have _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hdP.1.ne_zero⟩
    by_cases h1 : 1 ≤ t + a
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl (twistChar_ne_one hd2 hcop χ))
        (by simpa using h1)
    · have hgt : β ≤ ((t + a : ℝ) : ℂ).re := by simp; linarith
      have him : |((t + a : ℝ) : ℂ).im| ≤ H0 := by simp; linarith
      exact good_prime_twisted_LFunction_ne_zero hdP hdB χ _ hgt him
  have hu_pos : ∀ t : ℝ, 0 < t → ∀ χ : DirichletCharacter ℂ q0,
      liuF χ ((t + a : ℝ) : ℂ) ≠ 0 := by
    intro t ht χ
    have hprod_nz : (∏ χ : DirichletCharacter ℂ q0, liuF χ ((t + a : ℝ) : ℂ)) ≠ 0 :=
      ha_right_nz (t + a) (by linarith)
    exact Finset.prod_ne_zero_iff.mp hprod_nz χ (Finset.mem_univ χ)
  have hH : ∀ t : ℝ, 0 < t → AnalyticAt ℂ H (t : ℂ) := by
    intro t ht
    have hadd_pos : 0 < t + a := by linarith
    have hadd_ne : (t : ℂ) + (a : ℂ) ≠ 0 := by exact_mod_cast hadd_pos.ne'
    have hden_ne : (t : ℂ) + (a : ℂ) - (β : ℂ) ≠ 0 := by
      have h : 0 < t + a - β := by linarith
      exact_mod_cast h.ne'
    have htw' : ∀ χ : DirichletCharacter ℂ q0,
        let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hdP.1.ne_zero⟩
        DirichletCharacter.LFunction (twistChar q0 d χ) ((t : ℂ) + (a : ℂ)) ≠ 0 := by
      simpa [Complex.ofReal_add] using htw_pos t ht
    have hu' : ∀ χ : DirichletCharacter ℂ q0, liuF χ ((t : ℂ) + (a : ℂ)) ≠ 0 := by
      simpa [Complex.ofReal_add] using hu_pos t ht
    have hMR := analyticAt_liuMR_reg q0 d hd2 hcop hadd_ne htw' hu'
    have hcomp : AnalyticAt ℂ (fun z => liuMR_reg q0 d (z + (a : ℂ))) (t : ℂ) :=
      hMR.comp (f := fun z : ℂ => z + (a : ℂ)) (analyticAt_id.add analyticAt_const)
    have hfirst : AnalyticAt ℂ (fun z => (C_pos : ℂ) / (z + (a : ℂ) - (β : ℂ))) (t : ℂ) :=
      analyticAt_const.div ((analyticAt_id.add analyticAt_const).sub analyticAt_const) hden_ne
    exact hfirst.sub hcomp
  have hF : AnalyticOnNhd ℝ F (Set.Ioi 0) := fun t ht =>
    (Complex.reCLM.analyticAt _).comp
      (((hH t ht).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t))
  have hstart : Integrable (fun x => f x * Real.exp (-(2 : ℝ) * Y x)) μ := by
    have h2 : 1 < ((2 : ℂ) + (a : ℂ)).re := by simp; linarith
    have hd := (pos_density_euler_data hq2 hd2 hcop hβ_lt ha_gt_β.le hpos h2).1.norm
    refine hd.congr (ae_of_all _ fun x => ?_)
    dsimp only [f, Y]
    simp only [norm_mul, Complex.norm_real,
      Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [Real.norm_of_nonneg (hf0 x)]
  have he : ∀ t > (2 : ℝ), F t = RHConnections.PositiveLaplace.laplace f Y μ t := by
    intro t ht
    have htc : 1 < ((t : ℂ) + (a : ℂ)).re := by simp; linarith
    have hE := (pos_density_euler_data hq2 hd2 hcop hβ_lt ha_gt_β.le hpos htc).2
    rw [← real_laplace_eq_re]
    dsimp only [F, H]
    rw [hE]
  have hconv : ∀ t : ℝ, 0 < t → Integrable (fun x => f x * Real.exp (-t * Y x)) μ := fun t ht =>
    RHConnections.PositiveLaplace.laplace_integrable_of_positive_real_extension
      hf_meas hY_meas hf0 hY0 hF 2 hstart he t ht
  have hL : AnalyticOnNhd ℂ (RHConnections.PositiveLaplace.complexLaplace f Y μ) {s : ℂ | 0 < s.re} :=
    RHConnections.PositiveLaplace.complex_laplace_analytic hf_meas hY_meas hf0 hY0 hconv
  have hL_real : AnalyticOnNhd ℝ (fun t : ℝ =>
      (RHConnections.PositiveLaplace.complexLaplace f Y μ (t : ℂ)).re) (Set.Ioi 0) :=
    fun t ht => (Complex.reCLM.analyticAt _).comp
      (((hL (t : ℂ) (by simpa using ht)).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t))
  have h_eqOn : Set.EqOn F (fun t : ℝ =>
      (RHConnections.PositiveLaplace.complexLaplace f Y μ (t : ℂ)).re) (Set.Ioi 0) := by
    refine hF.eqOn_of_preconnected_of_eventuallyEq hL_real (convex_Ioi 0).isPreconnected
      (by norm_num : (3 : ℝ) ∈ Set.Ioi 0) ?_
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (2 : ℝ) < 3)] with t ht
    rw [he t ht, real_laplace_eq_re]
  have hF_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ F t := fun t ht => by
    rw [h_eqOn ht]
    change 0 ≤ (RHConnections.PositiveLaplace.complexLaplace f Y μ (t : ℂ)).re
    rw [real_laplace_eq_re]
    exact integral_nonneg fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le
  -- Now extract the positive order `k ≥ 1` of `liuUntwistedProd q0` at `(a : ℂ)`.
  have hord_2 : analyticOrderAt (liuUntwistedProd q0) (2 : ℂ) ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr (liuUntwistedProd_ne_zero_of_one_le_re q0 (by norm_num)))]
    exact WithTop.zero_ne_top
  have hord_a : analyticOrderAt (liuUntwistedProd q0) (a : ℂ) ≠ ⊤ :=
    (show AnalyticOnNhd ℂ (liuUntwistedProd q0) Set.univ from
      fun z _ => analyticAt_liuUntwistedProd_factor q0 z).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) (Set.mem_univ (a : ℂ)) hord_2
  obtain ⟨V, hV_an, hV_ne, hprod_fac⟩ :=
    (analyticAt_liuUntwistedProd_factor q0 (a : ℂ)).analyticOrderAt_ne_top.mp hord_a
  let k : ℕ := analyticOrderNatAt (liuUntwistedProd q0) (a : ℂ)
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hk0' : analyticOrderNatAt (liuUntwistedProd q0) (a : ℂ) = 0 := hk0
    have h0 : analyticOrderAt (liuUntwistedProd q0) (a : ℂ) = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hord_a, hk0', Nat.cast_zero]
    exact ((analyticAt_liuUntwistedProd_factor q0 (a : ℂ)).analyticOrderAt_ne_zero.mpr ha_zero) h0
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have htw_a : ∀ χ : DirichletCharacter ℂ q0,
      let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hdP.1.ne_zero⟩
      DirichletCharacter.LFunction (twistChar q0 d χ) (a : ℂ) ≠ 0 := fun χ => by
    dsimp only
    have _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hdP.1.ne_zero⟩
    exact good_prime_twisted_LFunction_ne_zero hdP hdB χ (a : ℂ)
      (by simp [ha_gt_β.le]) (by simp; linarith)
  have htw_an : AnalyticAt ℂ (liuTwistedLogDeriv q0 d) (a : ℂ) :=
    analyticAt_liuTwistedLogDeriv q0 d hd2 hcop htw_a
  have hV_div_an : AnalyticAt ℂ (fun z => deriv V z / V z) (a : ℂ) :=
    hV_an.deriv.div hV_an hV_ne
  have h_logDeriv : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∑ χ : DirichletCharacter ℂ q0, deriv (liuF χ) ((t + a : ℝ) : ℂ) / liuF χ ((t + a : ℝ) : ℂ) =
        (k : ℂ) / (t : ℂ) + deriv V ((t + a : ℝ) : ℂ) / V ((t + a : ℝ) : ℂ) := by
    have hV_ev : ∀ᶠ z : ℂ in 𝓝 (a : ℂ), V z ≠ 0 ∧ AnalyticAt ℂ V z :=
      (hV_an.continuousAt.eventually_ne hV_ne).and hV_an.eventually_analyticAt
    have hd_ev : ∀ᶠ z : ℂ in 𝓝 (a : ℂ),
        deriv (liuUntwistedProd q0) z = deriv (fun w => (w - (a : ℂ)) ^ k * V w) z := by
      obtain ⟨U, hU, hEq⟩ := eventuallyEq_iff_exists_mem.mp hprod_fac
      filter_upwards [interior_mem_nhds.mpr hU] with z hz
      exact (eventuallyEq_iff_exists_mem.mpr ⟨interior U, isOpen_interior.mem_nhds hz,
        fun w hw => hEq (interior_subset hw)⟩).deriv_eq
    have h_ev_c : ∀ᶠ z : ℂ in 𝓝 (a : ℂ),
        liuUntwistedProd q0 z = (z - (a : ℂ)) ^ k * V z ∧
          ((V z ≠ 0 ∧ AnalyticAt ℂ V z) ∧
            deriv (liuUntwistedProd q0) z = deriv (fun w => (w - (a : ℂ)) ^ k * V w) z) :=
      hprod_fac.and (hV_ev.and hd_ev)
    have h_cont_shift : Tendsto (fun t : ℝ => ((t + a : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
      have h0 : ContinuousAt (fun t : ℝ => ((t + a : ℝ) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp (continuous_id.add continuous_const).continuousAt
      have h0' : Tendsto (fun t : ℝ => ((t + a : ℝ) : ℂ)) (𝓝 0) (𝓝 (a : ℂ)) := by
        simpa using h0.tendsto
      exact h0'.mono_left nhdsWithin_le_nhds
    have h_small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 - a :=
      eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : (0 : ℝ) < 1 - a)))
    filter_upwards [h_cont_shift.eventually h_ev_c, h_small] with t ht ⟨ht_pos, _ht_lt⟩
    rcases ht with ⟨hprod_z, ⟨hVz_ne, hVz_an⟩, hderiv_z⟩
    let z : ℂ := ((t + a : ℝ) : ℂ)
    have hza : z - (a : ℂ) = (t : ℂ) := by
      dsimp [z]; push_cast; ring
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hprod_nz : liuUntwistedProd q0 z ≠ 0 := ha_right_nz (t + a) (by linarith)
    have hu_z : ∀ χ : DirichletCharacter ℂ q0, liuF χ z ≠ 0 := fun χ =>
      Finset.prod_ne_zero_iff.mp (by simpa [liuUntwistedProd] using hprod_nz) χ (Finset.mem_univ χ)
    have h_lhs :
        ∑ χ : DirichletCharacter ℂ q0, deriv (liuF χ) z / liuF χ z =
          deriv (liuUntwistedProd q0) z / liuUntwistedProd q0 z := by
      have h_df : deriv (liuUntwistedProd q0) z =
          ∑ χ : DirichletCharacter ℂ q0,
            (∏ j ∈ Finset.univ.erase χ, liuF j z) * deriv (liuF χ) z := by
        unfold liuUntwistedProd
        rw [deriv_fun_finsetProd (fun χ _ => (differentiable_liuF χ).differentiableAt)]
        simp [smul_eq_mul]
      rw [h_df, Finset.sum_div]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hsplit : liuUntwistedProd q0 z =
          liuF χ z * ∏ j ∈ Finset.univ.erase χ, liuF j z := by
        unfold liuUntwistedProd
        exact (Finset.mul_prod_erase Finset.univ (fun j => liuF j z) (Finset.mem_univ χ)).symm
      have h_erase_ne : (∏ j ∈ Finset.univ.erase χ, liuF j z) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hu_z j
      rw [hsplit]
      field_simp [h_erase_ne, hu_z χ]
    have h_rhs :
        deriv (liuUntwistedProd q0) z / liuUntwistedProd q0 z =
          (k : ℂ) / (t : ℂ) + deriv V z / V z := by
      have hpow_d : HasDerivAt (fun w : ℂ => (w - (a : ℂ)) ^ k)
          ((k : ℂ) * (z - (a : ℂ)) ^ (k - 1)) z := by
        have hid := (hasDerivAt_id z).sub_const (a : ℂ)
        convert (hid.pow k) using 1
        · funext w; rfl
        · simp
      have hmul_d : HasDerivAt (fun w : ℂ => (w - (a : ℂ)) ^ k * V w)
          ((k : ℂ) * (z - (a : ℂ)) ^ (k - 1) * V z + (z - (a : ℂ)) ^ k * deriv V z) z :=
        hpow_d.mul hVz_an.differentiableAt.hasDerivAt
      rw [hderiv_z, hmul_d.deriv, hprod_z]
      change ((k : ℂ) * (z - (a : ℂ)) ^ (k - 1) * V z + (z - (a : ℂ)) ^ k * deriv V z) /
          ((z - (a : ℂ)) ^ k * V z) =
        (k : ℂ) / (t : ℂ) + deriv V z / V z
      have hpow_split : (z - (a : ℂ)) ^ k = (z - (a : ℂ)) ^ (k - 1) * (z - (a : ℂ)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
      rw [hpow_split, hza]
      have hpow1_nz : (t : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ ht_c
      have hVz_ne' : V z ≠ 0 := hVz_ne
      field_simp [ht_c, hpow1_nz, hVz_ne']
    exact h_lhs.trans h_rhs
  have h_lim_tF : Tendsto (fun t : ℝ => (t : ℂ) * H (t : ℂ)) (𝓝[>] 0)
      (𝓝 ((k : ℂ) / ((Nat.totient q0 : ℂ) * (a : ℂ) * ((a : ℂ) - 1)))) := by
    have h_cont_shift : Tendsto (fun t : ℝ => ((t + a : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
      have h0 : Continuous (fun t : ℝ => ((t + a : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_id.add continuous_const)
      exact (by simpa using h0.continuousAt (x := (0 : ℝ)) |>.tendsto :
        Tendsto (fun t : ℝ => ((t + a : ℝ) : ℂ)) (𝓝 0) (𝓝 (a : ℂ))).mono_left nhdsWithin_le_nhds
    have ht_zero : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h_first : Tendsto (fun t : ℝ =>
        (t : ℂ) * ((C_pos : ℂ) / ((t : ℂ) + (a : ℂ) - (β : ℂ)))) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      have hden : Tendsto (fun t : ℝ => (t : ℂ) + (a : ℂ) - (β : ℂ)) (𝓝[>] 0)
          (𝓝 ((0 : ℂ) + (a : ℂ) - (β : ℂ))) :=
        (ht_zero.add_const _).sub_const _
      have hden_ne : (0 : ℂ) + (a : ℂ) - (β : ℂ) ≠ 0 := by
        simp only [zero_add]
        have h : a - β ≠ 0 := by linarith
        exact_mod_cast h
      simpa using ht_zero.mul (tendsto_const_nhds.div hden hden_ne)
    let Q : ℝ → ℂ := fun t =>
      (Nat.totient q0 : ℂ) * ((t + a : ℝ) : ℂ) * (((t + a : ℝ) : ℂ) - 1)
    have hQ_lim : Tendsto Q (𝓝[>] 0)
        (𝓝 ((Nat.totient q0 : ℂ) * (a : ℂ) * ((a : ℂ) - 1))) :=
      (tendsto_const_nhds.mul h_cont_shift).mul (h_cont_shift.sub_const 1)
    have hQ_ne : (Nat.totient q0 : ℂ) * (a : ℂ) * ((a : ℂ) - 1) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hphi_c (Complex.ofReal_ne_zero.mpr ha_pos.ne')) ?_
      have h1 : a - 1 ≠ 0 := by linarith
      exact_mod_cast h1
    let R_hol : ℝ → ℂ := fun t =>
      liuTwistedLogDeriv q0 d ((t + a : ℝ) : ℂ) - deriv V ((t + a : ℝ) : ℂ) / V ((t + a : ℝ) : ℂ) -
        1 - ((t + a : ℝ) : ℂ) * (liuD q0 d 1 - 1)
    have hR_lim : Tendsto R_hol (𝓝[>] 0)
        (𝓝 (liuTwistedLogDeriv q0 d (a : ℂ) - deriv V (a : ℂ) / V (a : ℂ) -
          1 - (a : ℂ) * (liuD q0 d 1 - 1))) :=
      (((htw_an.continuousAt.tendsto.comp h_cont_shift).sub
        (hV_div_an.continuousAt.tendsto.comp h_cont_shift)).sub tendsto_const_nhds).sub
        (h_cont_shift.mul tendsto_const_nhds)
    have h_sec : Tendsto (fun t : ℝ => (t : ℂ) * R_hol t / Q t) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      convert (ht_zero.mul hR_lim).div hQ_lim hQ_ne using 1
      simp
    have h_third : Tendsto (fun t : ℝ => (k : ℂ) / Q t) (𝓝[>] 0)
        (𝓝 ((k : ℂ) / ((Nat.totient q0 : ℂ) * (a : ℂ) * ((a : ℂ) - 1)))) :=
      tendsto_const_nhds.div hQ_lim hQ_ne
    have h_comb : Tendsto (fun t : ℝ =>
        (t : ℂ) * ((C_pos : ℂ) / ((t : ℂ) + (a : ℂ) - (β : ℂ))) -
          (t : ℂ) * R_hol t / Q t + (k : ℂ) / Q t) (𝓝[>] 0)
        (𝓝 ((k : ℂ) / ((Nat.totient q0 : ℂ) * (a : ℂ) * ((a : ℂ) - 1)))) := by
      simpa using (h_first.sub h_sec).add h_third
    refine h_comb.congr' ?_
    have h_small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 - a :=
      eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : (0 : ℝ) < 1 - a)))
    filter_upwards [h_logDeriv, h_small] with t hlog ⟨ht_pos, ht_lt⟩
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hza_ne1 : ((t + a : ℝ) : ℂ) ≠ 1 := by
      intro h1
      have := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.one_re] at this
      linarith
    have hQ_nz : Q t ≠ 0 := by
      dsimp only [Q]
      refine mul_ne_zero (mul_ne_zero hphi_c ?_) (sub_ne_zero.mpr hza_ne1)
      have hp : t + a ≠ 0 := by linarith
      exact_mod_cast hp
    dsimp only [H]
    rw [show (t : ℂ) + (a : ℂ) = ((t + a : ℝ) : ℂ) by push_cast; rfl]
    rw [liuMR_reg_of_ne_one q0 d hza_ne1, liuD_eq_twisted_sub_untwisted, hlog]
    change (t : ℂ) * ((C_pos : ℂ) / (((t + a : ℝ) : ℂ) - (β : ℂ))) -
        (t : ℂ) * R_hol t / Q t + (k : ℂ) / Q t =
      (t : ℂ) * ((C_pos : ℂ) / (((t + a : ℝ) : ℂ) - (β : ℂ)) -
        (liuTwistedLogDeriv q0 d ((t + a : ℝ) : ℂ) -
            ((k : ℂ) / (t : ℂ) + deriv V ((t + a : ℝ) : ℂ) / V ((t + a : ℝ) : ℂ)) - 1 -
          ((t + a : ℝ) : ℂ) * (liuD q0 d 1 - 1)) / Q t)
    dsimp only [R_hol]
    field_simp [ht_c, hQ_nz]
    ring
  have h_lim_real : Tendsto (fun t : ℝ => t * F t) (𝓝[>] 0)
      (𝓝 (-(k : ℝ) / ((Nat.totient q0 : ℝ) * a * (1 - a)))) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp h_lim_tF
    have heq_fn : (fun t : ℝ => ((t : ℂ) * H (t : ℂ)).re) = fun t : ℝ => t * F t := by
      ext t
      dsimp only [F]
      simp [Complex.mul_re]
    have hlim_val :
        ((k : ℂ) / ((Nat.totient q0 : ℂ) * (a : ℂ) * ((a : ℂ) - 1))).re =
          -(k : ℝ) / ((Nat.totient q0 : ℝ) * a * (1 - a)) := by
      have heq_c : (k : ℂ) / ((Nat.totient q0 : ℂ) * (a : ℂ) * ((a : ℂ) - 1)) =
          (((-(k : ℝ) / ((Nat.totient q0 : ℝ) * a * (1 - a)) : ℝ) : ℂ)) := by
        calc
          (k : ℂ) / ((Nat.totient q0 : ℂ) * (a : ℂ) * ((a : ℂ) - 1))
              = (k : ℂ) / -((Nat.totient q0 : ℂ) * (a : ℂ) * (1 - (a : ℂ))) := by
                  congr 1; ring
          _ = -((k : ℂ) / ((Nat.totient q0 : ℂ) * (a : ℂ) * (1 - (a : ℂ)))) := by rw [div_neg]
          _ = (((-(k : ℝ) / ((Nat.totient q0 : ℝ) * a * (1 - a)) : ℝ) : ℂ)) := by
                push_cast; ring
      rw [heq_c, Complex.ofReal_re]
    change Tendsto (fun t : ℝ => ((t : ℂ) * H (t : ℂ)).re) (𝓝[>] 0) _ at hre
    rw [heq_fn, hlim_val] at hre
    exact hre
  have h_nn : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t * F t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_nonneg ht.le (hF_nonneg t ht)
  have hge : 0 ≤ -(k : ℝ) / ((Nat.totient q0 : ℝ) * a * (1 - a)) :=
    ge_of_tendsto h_lim_real h_nn
  have hlt : -(k : ℝ) / ((Nat.totient q0 : ℝ) * a * (1 - a)) < 0 := by
    have hden : 0 < (Nat.totient q0 : ℝ) * a * (1 - a) := by
      have h1a : 0 < 1 - a := by linarith
      positivity
    exact div_neg_of_neg_of_pos (by linarith) hden
  linarith

/-- **Half-plane Mellin continuation (`Lemma 46.1`, p. 547):** A good prime
`d ∉ BadTwistBox` and one-sided positivity analytically continue `liuMR_reg q0 d`
to the whole half-plane `{s : ℂ | β < s.re}`. -/
theorem lemma_46_1_mellin_extension_of_good_prime {q0 d0 d : ℕ} (hmod : LiuModulusHyp q0 d0)
    [NeZero q0] (β H0 : ℝ) (hβ_gt : 1 / 2 < β) (hβ_lt : β < 1) (hH0 : 0 < H0)
    (hdP : d ∈ LiuPrimeClass q0 d0) (hdB : d ∉ BadTwistBox q0 d0 β H0)
    (C_pos : ℝ) (hC_pos : 0 ≤ C_pos)
    (hpos : ∀ x > (1 : ℝ),
      let _ : Fact d.Prime := ⟨hdP.1⟩
      0 ≤ (-1 : ℝ) * (x * liuLegendreRemainder q0 d (liuCSub q0 d) x) * x ^ (-β) + C_pos) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A {s : ℂ | β < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        let _ : Fact d.Prime := ⟨hdP.1⟩
        A s = liuMR_reg q0 d s := by
  have _ : Fact d.Prime := ⟨hdP.1⟩
  have hq2 : 2 ≤ q0 := liuModulusHyp_two_le hmod
  have hd2 : d ≠ 2 := by have := liuPrimeClass_mod_eight hmod hdP; omega
  have hcop : Nat.Coprime d q0 := liuPrimeClass_coprime hmod hdP
  have h_no_real : ∀ b : ℝ, β < b → liuUntwistedProd q0 (b : ℂ) ≠ 0 :=
    lemma_46_1_no_real_zero_of_good_prime hmod β H0 hβ_gt hβ_lt hH0 hdP hdB C_pos hC_pos hpos
  let f : ℝ → ℝ := fun x =>
    if 1 < x then max 0 (C_pos * x ^ (β - 1) - liuLegendreRemainder q0 d (liuCSub q0 d) x) * x ^ (-β)
    else 0
  let Y : ℝ → ℝ := fun x => max 0 (Real.log x)
  let μ : Measure ℝ := volume.restrict (Set.Ioi 1)
  have hf_meas : Measurable f := measurable_pos_density q0 d β C_pos (liuCSub q0 d) β
  have hY_meas : Measurable Y := measurable_const.max Real.measurable_log
  have hf0 : ∀ x, 0 ≤ f x := pos_density_nonneg q0 d β C_pos (liuCSub q0 d) β
  have hY0 : ∀ x, 0 ≤ Y x := fun _ => le_max_left _ _
  let H : ℂ → ℂ := fun z => (C_pos : ℂ) / z - liuMR_reg q0 d (z + (β : ℂ))
  let F : ℝ → ℝ := fun t => (H (t : ℂ)).re
  have hH : ∀ t : ℝ, 0 < t → AnalyticAt ℂ H (t : ℂ) := by
    intro t ht
    have hadd_pos : 0 < t + β := by linarith
    have hadd_ne : (t : ℂ) + (β : ℂ) ≠ 0 := by exact_mod_cast hadd_pos.ne'
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have htw' : ∀ χ : DirichletCharacter ℂ q0,
        let _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hdP.1.ne_zero⟩
        DirichletCharacter.LFunction (twistChar q0 d χ) ((t : ℂ) + (β : ℂ)) ≠ 0 := by
      intro χ
      dsimp only
      have _ : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) hdP.1.ne_zero⟩
      by_cases h1 : 1 ≤ t + β
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl (twistChar_ne_one hd2 hcop χ))
          (by simpa using h1)
      · exact good_prime_twisted_LFunction_ne_zero hdP hdB χ _
          (by simp; linarith) (by simp; linarith)
    have hu' : ∀ χ : DirichletCharacter ℂ q0, liuF χ ((t : ℂ) + (β : ℂ)) ≠ 0 := by
      intro χ
      have hnz := h_no_real (t + β) (by linarith)
      exact Finset.prod_ne_zero_iff.mp (by simpa [liuUntwistedProd] using hnz) χ (Finset.mem_univ χ)
    have hMR := analyticAt_liuMR_reg q0 d hd2 hcop hadd_ne htw' hu'
    have hcomp : AnalyticAt ℂ (fun z => liuMR_reg q0 d (z + (β : ℂ))) (t : ℂ) :=
      hMR.comp (f := fun z : ℂ => z + (β : ℂ)) (analyticAt_id.add analyticAt_const)
    exact (analyticAt_const.div analyticAt_id ht_ne).sub hcomp
  have hF : AnalyticOnNhd ℝ F (Set.Ioi 0) := fun t ht =>
    (Complex.reCLM.analyticAt _).comp
      (((hH t ht).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t))
  have hstart : Integrable (fun x => f x * Real.exp (-(2 : ℝ) * Y x)) μ := by
    have h2 : 1 < ((2 : ℂ) + (β : ℂ)).re := by simp; linarith
    have hd := (pos_density_euler_data hq2 hd2 hcop hβ_lt le_rfl hpos h2).1.norm
    refine hd.congr (ae_of_all _ fun x => ?_)
    dsimp only [f, Y]
    simp only [norm_mul, Complex.norm_real,
      Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [Real.norm_of_nonneg (hf0 x)]
  have he : ∀ t > (2 : ℝ), F t = RHConnections.PositiveLaplace.laplace f Y μ t := by
    intro t ht
    have htc : 1 < ((t : ℂ) + (β : ℂ)).re := by simp; linarith
    have hE := (pos_density_euler_data hq2 hd2 hcop hβ_lt le_rfl hpos htc).2
    rw [← real_laplace_eq_re]
    dsimp only [F, H]
    rw [hE]
    ring
  have hconv : ∀ t : ℝ, 0 < t → Integrable (fun x => f x * Real.exp (-t * Y x)) μ := fun t ht =>
    RHConnections.PositiveLaplace.laplace_integrable_of_positive_real_extension
      hf_meas hY_meas hf0 hY0 hF 2 hstart he t ht
  have hL : AnalyticOnNhd ℂ (RHConnections.PositiveLaplace.complexLaplace f Y μ) {s : ℂ | 0 < s.re} :=
    RHConnections.PositiveLaplace.complex_laplace_analytic hf_meas hY_meas hf0 hY0 hconv
  let A : ℂ → ℂ := fun s =>
    (C_pos : ℂ) / (s - (β : ℂ)) - RHConnections.PositiveLaplace.complexLaplace f Y μ (s - (β : ℂ))
  refine ⟨A, ?_, ?_⟩
  · intro s hs
    have hs_pos : 0 < (s - (β : ℂ)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [Set.mem_ofPred.mp hs]
    have hs_ne : s - (β : ℂ) ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hs_pos
      exact lt_irrefl _ hs_pos
    have hsub : AnalyticAt ℂ (fun z => z - (β : ℂ)) s := analyticAt_id.sub analyticAt_const
    exact (analyticAt_const.div hsub hs_ne).sub ((hL _ hs_pos).comp (f := fun z : ℂ => z - (β : ℂ)) hsub)
  · intro s hs
    dsimp only [A]
    have hE := (pos_density_euler_data hq2 hd2 hcop hβ_lt le_rfl hpos (s := s - (β : ℂ))
      (by simpa [sub_add_cancel] using hs)).2
    rw [hE]
    ring_nf

/-- **Full Lean closure of Liu `Lemma 46.1` (`p. 547`):**
For any prime `d ∈ LiuPrimeClass q0 d0` outside `BadTwistBox q0 d0 β H0` and normalized
constant `liuCSub q0 d`, one-sided Mellin positivity of `liuLegendreRemainder q0 d (liuCSub q0 d)`
implies `riemannZeta s ≠ 0` on `{s : ℂ | β < s.re ∧ |s.im| ≤ H0}`. -/
theorem lemma_46_1_nonvanishing_of_good_prime {q0 d0 d : ℕ} (hmod : LiuModulusHyp q0 d0)
    [NeZero q0] (β H0 : ℝ) (hβ_gt : 1 / 2 < β) (hβ_lt : β < 1) (hH0 : 0 < H0)
    (hdP : d ∈ LiuPrimeClass q0 d0) (hdB : d ∉ BadTwistBox q0 d0 β H0)
    (C_pos : ℝ) (hC_pos : 0 ≤ C_pos)
    (hpos : ∀ x > (1 : ℝ),
      let _ : Fact d.Prime := ⟨hdP.1⟩
      0 ≤ (-1 : ℝ) * (x * liuLegendreRemainder q0 d (liuCSub q0 d) x) * x ^ (-β) + C_pos) :
    ∀ s : ℂ, β < s.re → |s.im| ≤ H0 → riemannZeta s ≠ 0 := by
  have _ : Fact d.Prime := ⟨hdP.1⟩
  have hq2 : 2 ≤ q0 := liuModulusHyp_two_le hmod
  have hd2 : d ≠ 2 := by have := liuPrimeClass_mod_eight hmod hdP; omega
  have hcop : Nat.Coprime d q0 := liuPrimeClass_coprime hmod hdP
  have hphi_c : (Nat.totient q0 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  obtain ⟨A, hA_an, hA_eq⟩ :=
    lemma_46_1_mellin_extension_of_good_prime hmod β H0 hβ_gt hβ_lt hH0 hdP hdB C_pos hC_pos hpos
  intro ρ hρ_re hρ_im
  by_cases h1 : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hρ_lt1 : ρ.re < 1 := lt_of_not_ge h1
  let β' : ℝ := (β + ρ.re) / 2
  have hβ'_gt : β < β' := by dsimp [β']; linarith
  have hβ'_lt : β' < ρ.re := by dsimp [β']; linarith
  let K : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' (Set.Icc β' 1 ×ˢ Set.Icc (-H0) H0)
  have hK_cpt : IsCompact K := by
    have hcont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  let twProd : ℂ → ℂ := fun s =>
    ∏ χ : DirichletCharacter ℂ q0, DirichletCharacter.LFunction (twistChar q0 d χ) s
  have htw_cont : Continuous twProd := continuous_finsetProd _ fun χ _ =>
    (DirichletCharacter.differentiable_LFunction (twistChar_ne_one hd2 hcop χ)).continuous
  let U : Set ℂ := {s : ℂ | twProd s ≠ 0}
  have hU_open : IsOpen U := isOpen_compl_singleton.preimage htw_cont
  have hK_sub : K ⊆ U := by
    intro w hw
    rcases hw with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hre : β ≤ ((x : ℂ) + (y : ℂ) * Complex.I).re := by simp; linarith [hx.1]
    have him : |((x : ℂ) + (y : ℂ) * Complex.I).im| ≤ H0 := by
      simp [abs_le]
      exact ⟨hy.1, hy.2⟩
    exact Finset.prod_ne_zero_iff.mpr fun χ _ =>
      good_prime_twisted_LFunction_ne_zero hdP hdB χ _ hre him
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_cpt.exists_thickening_subset_open hU_open hK_sub
  let Ω : Set ℂ := {s : ℂ | β' < s.re ∧ |s.im| < H0 + δ}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    rcases Set.mem_ofPred.mp hx with ⟨hx_re, hx_im⟩
    rcases Set.mem_ofPred.mp hy with ⟨hy_re, hy_im⟩
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | _
      · simp at hab; subst hab; simpa using hy_re
      · rcases eq_or_lt_of_le hb with rfl | _
        · simp at hab; subst hab; simpa using hx_re
        · nlinarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have htri : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      rcases eq_or_lt_of_le ha with rfl | _
      · simp at hab; subst hab; simpa using hy_im
      · rcases eq_or_lt_of_le hb with rfl | _
        · simp at hab; subst hab; simpa using hx_im
        · nlinarith
  have hΩ_pre : IsPreconnected Ω := hΩ_conv.isPreconnected
  have hΩ_tw : ∀ s ∈ Ω, ∀ χ : DirichletCharacter ℂ q0,
      DirichletCharacter.LFunction (twistChar q0 d χ) s ≠ 0 := by
    intro s hs χ
    rcases hs with ⟨hs_re, hs_im⟩
    by_cases hs1 : 1 ≤ s.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl (twistChar_ne_one hd2 hcop χ)) hs1
    · have hs_lt1 : s.re < 1 := lt_of_not_ge hs1
      let y0 : ℝ := max (-H0) (min H0 s.im)
      have hy0_lo : -H0 ≤ y0 := le_max_left _ _
      have hy0_hi : y0 ≤ H0 := max_le (by linarith) (min_le_left _ _)
      let w : ℂ := (s.re : ℂ) + (y0 : ℂ) * Complex.I
      have hwK : w ∈ K := ⟨(s.re, y0), ⟨⟨hs_re.le, hs_lt1.le⟩, ⟨hy0_lo, hy0_hi⟩⟩, rfl⟩
      have hdiff_im : |s.im - y0| < δ := by
        dsimp only [y0]
        rcases le_or_gt s.im H0 with hle1 | hgt1
        · rcases le_or_gt (-H0) s.im with hle2 | hlt2
          · rw [min_eq_right hle1, max_eq_right hle2, sub_self, abs_zero]
            exact hδ_pos
          · have : min H0 s.im = s.im := min_eq_right hle1
            rw [this, max_eq_left hlt2.le]
            have hlt_abs : -s.im < H0 + δ := (abs_lt.mp hs_im).1 |> fun h => by linarith
            rw [abs_of_nonpos (by linarith)]
            linarith
        · have : min H0 s.im = H0 := min_eq_left hgt1.le
          rw [this, max_eq_right (by linarith : -H0 ≤ H0)]
          have hlt_abs : s.im < H0 + δ := (abs_lt.mp hs_im).2
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hdist : dist s w < δ := by
        rw [Complex.dist_eq]
        have hsw : s - w = ((s.im - y0 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [w]
          · simp [w]
        rw [hsw, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
        exact hdiff_im
      have hmem : s ∈ Metric.thickening δ K := Metric.mem_thickening_iff.mpr ⟨w, hwK, hdist⟩
      have hprod_nz : twProd s ≠ 0 := hthick hmem
      exact Finset.prod_ne_zero_iff.mp hprod_nz χ (Finset.mem_univ χ)
  let g : ℂ → ℂ := fun s =>
    liuTwistedLogDeriv q0 d s - 1 - s * (liuD q0 d 1 - 1) -
      (Nat.totient q0 : ℂ) * s * (s - 1) * A s
  have hg_an : AnalyticOnNhd ℂ g Ω := by
    intro s hs
    have hs_β : β < s.re := lt_trans hβ'_gt hs.1
    have htw_an := analyticAt_liuTwistedLogDeriv q0 d hd2 hcop (hΩ_tw s hs)
    have hA_s := hA_an s hs_β
    have hlin : AnalyticAt ℂ (fun z => (Nat.totient q0 : ℂ) * z * (z - 1)) s :=
      (analyticAt_const.mul analyticAt_id).mul (analyticAt_id.sub analyticAt_const)
    exact ((htw_an.sub analyticAt_const).sub (analyticAt_id.mul analyticAt_const)).sub
      (hlin.mul hA_s)
  have h2_mem : (2 : ℂ) ∈ Ω := ⟨by simp; linarith, by simp; positivity⟩
  have hρ_mem : ρ ∈ Ω := ⟨hβ'_lt, lt_of_le_of_lt hρ_im (by linarith)⟩
  have h_agree : deriv (liuUntwistedProd q0) =ᶠ[𝓝 (2 : ℂ)] fun s => g s * liuUntwistedProd q0 s := by
    have hnear : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnear] with s (hs : 1 < s.re)
    have hs0 : s ≠ 0 := by intro h; simp [h] at hs; linarith
    have hs1 : s ≠ 1 := by intro h; simp [h] at hs
    have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hu_nz : ∀ χ : DirichletCharacter ℂ q0, liuF χ s ≠ 0 := fun χ =>
      liuF_ne_zero_of_one_le_re χ hs.le
    have h_deriv : deriv (liuUntwistedProd q0) s =
        (∑ χ : DirichletCharacter ℂ q0, deriv (liuF χ) s / liuF χ s) * liuUntwistedProd q0 s := by
      unfold liuUntwistedProd
      rw [deriv_fun_finsetProd (fun χ _ => (differentiable_liuF χ).differentiableAt), Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hsplit : (∏ j : DirichletCharacter ℂ q0, liuF j s) =
          liuF χ s * ∏ j ∈ Finset.univ.erase χ, liuF j s :=
        (Finset.mul_prod_erase Finset.univ (fun j => liuF j s) (Finset.mem_univ χ)).symm
      rw [smul_eq_mul, mul_comm]
      calc
        deriv (liuF χ) s * ∏ j ∈ Finset.univ.erase χ, liuF j s
            = (deriv (liuF χ) s / liuF χ s * liuF χ s) * ∏ j ∈ Finset.univ.erase χ, liuF j s := by
                rw [div_mul_cancel₀ _ (hu_nz χ)]
        _ = deriv (liuF χ) s / liuF χ s * ∏ j : DirichletCharacter ℂ q0, liuF j s := by
                rw [hsplit, mul_assoc]
    rw [h_deriv]
    congr 1
    dsimp only [g]
    have hmr : (Nat.totient q0 : ℂ) * s * (s - 1) * A s =
        liuD q0 d s - 1 - s * (liuD q0 d 1 - 1) := by
      rw [hA_eq s hs, liuMR_reg_of_ne_one q0 d hs1]
      field_simp [hphi_c, hs0, hsub1]
    rw [hmr, liuD_eq_twisted_sub_untwisted q0 d s]
    ring
  have h_no_zero := RHConnections.PoleCompensation.no_zero_of_logDerivative_extension
    hΩ_open hΩ_pre h2_mem (fun z _ => analyticAt_liuUntwistedProd_factor q0 z) hg_an
    (liuUntwistedProd_ne_zero_of_one_le_re q0 (by norm_num)) h_agree ρ hρ_mem
  exact riemannZeta_ne_zero_of_liuUntwistedProd_ne_zero q0 (by linarith) h_no_zero

/-! ### 5. Exact Missing Analytic Theorem (`Proposition 46.2`) & Clean Bridge -/

/-- **First missing analytic theorem (Power-saving `BadTwistBox` count, `Prop 46.2`,
pp. 548–549):** For every `(β, H0)` (`1/2 < β < 1`, `H0 > 0`), the exceptional prime set
`BadTwistBox q0 d0 β H0` satisfies `#{1 ≤ d ≤ X : d ∈ BadTwistBox q0 d0 β H0} ≤ C X^{1 - δ}`
for some `C ≥ 0` and `δ > 0`. -/
def Prop46_2_BadTwistCountObligation (q0 d0 : ℕ) [NeZero q0] : Prop :=
  ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
    ∃ (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
      ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (· ∈ BadTwistBox q0 d0 β H0)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

/-- **Dirichlet AP prime-reciprocal divergence (`[52, Cor 4.12(c)]`, `Prop 46.2` p. 549).** -/
def DirichletAPReciprocalDivergence (q0 d0 : ℕ) : Prop :=
  ¬ Summable (fun d : LiuPrimeClass q0 d0 => ((d : ℕ) : ℝ)⁻¹)

/-- Compatibility bridge feeding `LiuModulusHyp`, `DirichletAPReciprocalDivergence`,
`Prop46_2_BadTwistCountObligation`, and `parts_II_to_V_witness` into
`PartVIMellinAndBox.SeparatedLiuHoles q0 (LiuPrimeClass q0 d0) (liuCSub q0)`. -/
def separatedLiuHoles_of_part_vi_bridge {q0 d0 : ℕ}
    (hmod : LiuModulusHyp q0 d0) [NeZero q0]
    (hP_div : DirichletAPReciprocalDivergence q0 d0)
    (hProp46_2 : Prop46_2_BadTwistCountObligation q0 d0)
    (hPartsII_V :
      ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
        ∀ d ∈ LiuPrimeClass q0 d0, ∀ [Fact d.Prime],
          ∃ ε φ X0 : ℝ,
            0 < ε ∧ ε < 1 / 100 ∧ -(1 / 2 : ℝ) + 6 * ε < β - 1 ∧
            0 ≤ φ ∧ 2 ≤ X0 ∧
            2 * (64 * φ + 3) + 2 * (Real.log 4 + 4) ≤ X0 ^ ((β - 1) - (-(1 / 2 : ℝ) + 6 * ε)) ∧
            (∀ y : ℝ, X0 ≤ y →
              ∃ (c delta s j_gamma j_Z D b_p A n_d m R f a u v R_q0_x1 R_1_x1 x1 : ℝ),
                3 ≤ b_p ∧ 128 ≤ Real.log b_p ∧ b_p ≤ f * a * (Real.log b_p) ^ 4 ∧ 0 < D ∧ 0 ≤ f * a ∧
                0 ≤ c + 2 * delta + s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma) + j_Z ∧
                j_Z ≤ D * (b_p + f * a * (Real.log b_p) ^ 4 - A) ∧
                j_gamma ≤ b_p ∧ 1 ≤ x1 ∧ x1 ^ 4 ≤ b_p ∧ 0 ≤ s ∧ s ≤ 4 * D / b_p ^ 2 ∧
                c ≤ n_d * (A - m * R + f * a * (Real.log b_p) ^ 4) ∧
                delta ≤ D * (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2)) ∧
                (1 - 4 / b_p ^ 2) * D ≤ n_d ∧ n_d ≤ D ∧
                0 ≤ A + f * a * (Real.log b_p) ^ 4 ∧
                R = a * v * (liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (liuCSub q0 d) (Nat.floor y : ℝ) - R_q0_x1) +
                    a * u * R_1_x1 ∧
                0 < a ∧ 0 < v ∧ 0 < m ∧ 0 ≤ u ∧ u / v ≤ Real.log b_p ∧ f = φ * u ∧
                Real.log b_p ≤ 2 * (Nat.floor y : ℝ) ^ ε ∧
                Real.sqrt (Nat.floor y : ℝ) ≤ m ∧
                |R_q0_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ) ∧
                |R_1_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ))) :
    SeparatedLiuHoles q0 (LiuPrimeClass q0 d0) (liuCSub q0) where
  hq0 := hmod.1
  hP_prime _ hd := hd.1
  hP_div := hP_div
  prop_46_2_bad_box_and_nonvanishing β H0 hβ_gt hβ_lt hH0 := by
    obtain ⟨C, δ, hC, hδ, hcount⟩ := hProp46_2 β H0 hβ_gt hβ_lt hH0
    refine ⟨BadTwistBox q0 d0 β H0, C, δ, hC, hδ, ?_, ?_⟩
    · intro X hX
      refine ⟨1, fun _ => 1, one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
      simpa using hcount X hX
    · intro d hdP _ hdB C_pos hC_pos hpos s hs_re hs_im
      exact lemma_46_1_nonvanishing_of_good_prime hmod β H0 hβ_gt hβ_lt hH0
        hdP hdB C_pos hC_pos hpos s hs_re hs_im
  parts_II_to_V_witness := hPartsII_V

/-- **Direct clean Part VI + Parts II–V closure (`RiemannHypothesis`):**
Consumes `Prop46_2_BadTwistCountObligation q0 d0` on `BadTwistBox q0 d0 β H0` directly
together with `DirichletAPReciprocalDivergence q0 d0`, the proved
`lemma_46_1_nonvanishing_of_good_prime`, and `parts_II_to_V_witness` at `liuCSub q0`. -/
theorem rh_of_liu_part_vi_bridge {q0 d0 : ℕ}
    (hmod : LiuModulusHyp q0 d0) [NeZero q0]
    (hP_div : DirichletAPReciprocalDivergence q0 d0)
    (hProp46_2 : Prop46_2_BadTwistCountObligation q0 d0)
    (hPartsII_V :
      ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
        ∀ d ∈ LiuPrimeClass q0 d0, ∀ [Fact d.Prime],
          ∃ ε φ X0 : ℝ,
            0 < ε ∧ ε < 1 / 100 ∧ -(1 / 2 : ℝ) + 6 * ε < β - 1 ∧
            0 ≤ φ ∧ 2 ≤ X0 ∧
            2 * (64 * φ + 3) + 2 * (Real.log 4 + 4) ≤ X0 ^ ((β - 1) - (-(1 / 2 : ℝ) + 6 * ε)) ∧
            (∀ y : ℝ, X0 ≤ y →
              ∃ (c delta s j_gamma j_Z D b_p A n_d m R f a u v R_q0_x1 R_1_x1 x1 : ℝ),
                3 ≤ b_p ∧ 128 ≤ Real.log b_p ∧ b_p ≤ f * a * (Real.log b_p) ^ 4 ∧ 0 < D ∧ 0 ≤ f * a ∧
                0 ≤ c + 2 * delta + s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma) + j_Z ∧
                j_Z ≤ D * (b_p + f * a * (Real.log b_p) ^ 4 - A) ∧
                j_gamma ≤ b_p ∧ 1 ≤ x1 ∧ x1 ^ 4 ≤ b_p ∧ 0 ≤ s ∧ s ≤ 4 * D / b_p ^ 2 ∧
                c ≤ n_d * (A - m * R + f * a * (Real.log b_p) ^ 4) ∧
                delta ≤ D * (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2)) ∧
                (1 - 4 / b_p ^ 2) * D ≤ n_d ∧ n_d ≤ D ∧
                0 ≤ A + f * a * (Real.log b_p) ^ 4 ∧
                R = a * v * (liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (liuCSub q0 d) (Nat.floor y : ℝ) - R_q0_x1) +
                    a * u * R_1_x1 ∧
                0 < a ∧ 0 < v ∧ 0 < m ∧ 0 ≤ u ∧ u / v ≤ Real.log b_p ∧ f = φ * u ∧
                Real.log b_p ≤ 2 * (Nat.floor y : ℝ) ^ ε ∧
                Real.sqrt (Nat.floor y : ℝ) ≤ m ∧
                |R_q0_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ) ∧
                |R_1_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ))) :
    RiemannHypothesis :=
  rh_of_separated_liu_holes (separatedLiuHoles_of_part_vi_bridge hmod hP_div hProp46_2 hPartsII_V)

end RHAssembly.PartVI.AnalyticBridge
