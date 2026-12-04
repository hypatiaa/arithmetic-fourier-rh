import PartVIAnalyticBridge
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Proposition 46.2 — Theta Functional Equation, `K(s)` Strip Bounds, and Three-Lines Lower Bound

Implements the first half of Baiying Liu's `Proposition 46.2` (`arXiv:2611.38136v1`, p. 548)
in Lean 4.35.0 additively on top of `RH_LIU_SERNAU_ASSEMBLY_v0_3_20261202`:

1. **Primitive twist & parity (`Section 1`):**
   - `primTwist q0 d χ` of conductor `Q = χ.conductor * d`, proved primitive (`IsPrimitive`),
     with parity `j = if (primTwist q0 d χ).Even then 0 else 1` independent of `d ∈ LiuPrimeClass q0 d0`.
   - Zero-equivalence `LFunction (twistChar q0 d χ) s = 0 ↔ LFunction (primTwist q0 d χ) s = 0` on `0 < Re s`.
2. **Primitive Gauss sum & root number (`Section 2`):**
   - Parseval proof on `ZMod Q` that `‖gaussSum ψ stdAddChar‖ ^ 2 = Q` and `‖rootNumber ψ‖ = 1`
     for every primitive character `ψ mod Q` (`Q ≥ 1`).
3. **Theta series, functional equation (`[52, Thm 10.6]`), `K(s)` bounds, and Three-Lines (`Section 3`):**
   - `liuTheta`, `liuGamma`, `liuM`, `liuK`, `liuJ`.
   - Functional equation `liuTheta (fun n => ψ n) j y = rootNumber ψ * liuTheta (fun n => ψ⁻¹ n) j (1 / (Q * y))`.
   - Boundary bounds on `Re s = 1/2` (`≪ 1 + J_d^2`) and `Re s = 2` (`≪ T_an⁻¹`),
     `PhragmenLindelof.vertical_strip` with `κ = (β - 1/2)/8`, and `zero_in_box_implies_J_gt`.

Attribution:
- Mathematical source: Baiying Liu (`arXiv:2611.38136v1`, §46.2 p. 548) and Montgomery–Vaughan (`[52]`, Thm 10.6).
- Prepared for `saphir` (Vision seat).
-/

noncomputable section

namespace RHAssembly.PartVI.Prop46_2

open Complex Real MeasureTheory Set Finset Filter Topology ArithmeticFunction DirichletCharacter
open HurwitzZeta ZMod AddChar
open scoped Classical ComplexConjugate
open RHAssembly
open RHAssembly.LiuSpine
open RHAssembly.PartVI
open RHAssembly.PartVI.AnalyticBridge

/-! ### 1. Primitive Twist `primTwist`, CRT Primitivity, Parity, and Zero Equivalence -/

/-- Primitive quadratic twist `χ^* (· / d)` of modulus `Q = χ.conductor * d` (`§46.2`, p. 548). -/
def primTwist (q0 d : ℕ) [NeZero q0] [Fact d.Prime] (χ : DirichletCharacter ℂ q0) :
    DirichletCharacter ℂ (χ.conductor * d) :=
  letI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  χ.primitiveCharacter.changeLevel (Nat.dvd_mul_right χ.conductor d) *
    (legendreDirichletChar d).changeLevel (Nat.dvd_mul_left d χ.conductor)

lemma twistChar_eq_changeLevel_primTwist {q0 d : ℕ} [NeZero q0] [Fact d.Prime]
    (χ : DirichletCharacter ℂ q0) :
    twistChar q0 d χ =
      (primTwist q0 d χ).changeLevel (mul_dvd_mul χ.conductor_dvd_level (dvd_refl d)) := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
  have : NeZero (χ.conductor * d) :=
    ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
  unfold twistChar primTwist
  rw [MonoidHom.map_mul]
  congr 1
  · conv_lhs => rw [← DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)]
    rw [← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans]
  · rw [← DirichletCharacter.changeLevel_trans]

lemma legendreDirichletChar_isPrimitive {d : ℕ} [Fact d.Prime] (hd2 : d ≠ 2) :
    (legendreDirichletChar d).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hd : d.Prime := Fact.out
  rcases hd.eq_one_or_self_of_dvd _ (legendreDirichletChar d).conductor_dvd_level with h1 | hself
  · exfalso
    exact legendreDirichletChar_ne_one hd2
      ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1)
  · exact hself

private lemma zmod_eq_one_of_nat_cast {M k : ℕ} [NeZero M] (h1 : k ≡ 1 [MOD M]) :
    (k : ZMod M) = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact h1

lemma primTwist_isPrimitive {q0 d : ℕ} [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) (χ : DirichletCharacter ℂ q0) :
    (primTwist q0 d χ).IsPrimitive := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have hd : d.Prime := Fact.out
  have hcop_cd : Nat.Coprime χ.conductor d := (hcop.coprime_dvd_right χ.conductor_dvd_level).symm
  have : NeZero (χ.conductor * d) := ⟨mul_ne_zero (NeZero.ne χ.conductor) hd.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def]
  refine dvd_antisymm (DirichletCharacter.conductor_dvd_level _) ?_
  have hfac := (primTwist q0 d χ).factorsThrough_conductor
  set M := (primTwist q0 d χ).conductor
  have hM_dvd : M ∣ χ.conductor * d := DirichletCharacter.conductor_dvd_level _
  have hM_ne : M ≠ 0 := DirichletCharacter.conductor_ne_zero _
  have : NeZero M := ⟨hM_ne⟩
  have hd_dvd_M : d ∣ M := by
    by_contra hd_not
    have hcop_dM : Nat.Coprime d M := hd.coprime_iff_not_dvd.mpr hd_not
    have hM_dvd_c : M ∣ χ.conductor := hcop_dM.symm.dvd_of_dvd_mul_right hM_dvd
    obtain ⟨u_d, hu_d⟩ : ∃ u : (ZMod d)ˣ, legendreDirichletChar d u ≠ 1 := by
      by_contra hall
      push Not at hall
      exact legendreDirichletChar_ne_one hd2 (by ext u; simpa using hall u)
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop_cd 1 u_d.val.val
    have hkc : Nat.Coprime k χ.conductor := by
      rw [← ZMod.isUnit_iff_coprime, zmod_eq_one_of_nat_cast hk1]
      exact isUnit_one
    have hkd : Nat.Coprime k d := by
      have : (k : ZMod d) = (u_d : ZMod d) := by
        rw [← ZMod.natCast_zmod_val (u_d : ZMod d), ZMod.natCast_eq_natCast_iff]
        exact hk2
      rw [← ZMod.isUnit_iff_coprime, this]
      exact u_d.isUnit
    have hk_cop : Nat.Coprime k (χ.conductor * d) := hkc.mul_right hkd
    let u := ZMod.unitOfCoprime k hk_cop
    have hum : ZMod.unitsMap hM_dvd u = 1 := by
      rw [Units.ext_iff, ZMod.unitsMap_val, Units.val_one, ZMod.coe_unitOfCoprime,
        ZMod.cast_natCast hM_dvd]
      exact zmod_eq_one_of_nat_cast (hk1.of_dvd hM_dvd_c)
    have hpt1 : primTwist q0 d χ (u : ZMod (χ.conductor * d)) = 1 := by
      rcases hfac with ⟨_, χ0, hχ0⟩
      have hval : ((u : ZMod (χ.conductor * d)).cast : ZMod M) = 1 := by
        simpa [ZMod.unitsMap_val] using congrArg Units.val hum
      rw [hχ0, DirichletCharacter.changeLevel_eq_cast_of_dvd]
      change χ0 ((u : ZMod (χ.conductor * d)).cast : ZMod M) = 1
      rw [hval, MulChar.map_one]
    have hu_c : ((u : ZMod (χ.conductor * d)).cast : ZMod χ.conductor) = 1 := by
      change ZMod.castHom (Nat.dvd_mul_right χ.conductor d) (ZMod χ.conductor)
        (u : ZMod (χ.conductor * d)) = 1
      rw [ZMod.coe_unitOfCoprime, map_natCast, zmod_eq_one_of_nat_cast hk1]
    have hu_d' : ((u : ZMod (χ.conductor * d)).cast : ZMod d) = u_d := by
      change ZMod.castHom (Nat.dvd_mul_left d χ.conductor) (ZMod d)
        (u : ZMod (χ.conductor * d)) = u_d
      rw [ZMod.coe_unitOfCoprime, map_natCast, ← ZMod.natCast_zmod_val (u_d : ZMod d),
        ZMod.natCast_eq_natCast_iff]
      exact hk2
    have hpt2 : primTwist q0 d χ (u : ZMod (χ.conductor * d)) = legendreDirichletChar d u_d := by
      unfold primTwist
      rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
        DirichletCharacter.changeLevel_eq_cast_of_dvd]
      change χ.primitiveCharacter ((u : ZMod (χ.conductor * d)).cast : ZMod χ.conductor) *
        legendreDirichletChar d ((u : ZMod (χ.conductor * d)).cast : ZMod d) = _
      rw [hu_c, hu_d', MulChar.map_one, one_mul]
    exact hu_d (hpt2.symm.trans hpt1)
  have hc_dvd_M : χ.conductor ∣ M := by
    obtain ⟨m0, hm0_eq⟩ := hd_dvd_M
    have hm0_dvd_c : m0 ∣ χ.conductor := by
      rw [hm0_eq, mul_comm d m0] at hM_dvd
      exact Nat.dvd_of_mul_dvd_mul_right hd.pos hM_dvd
    have hm0_ne : m0 ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne χ.conductor) hm0_dvd_c
    have : NeZero m0 := ⟨hm0_ne⟩
    have hcop_m0d : Nat.Coprime m0 d := hcop_cd.coprime_dvd_left hm0_dvd_c
    have hfac_prim : χ.primitiveCharacter.FactorsThrough m0 := by
      refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap hm0_dvd_c).mpr fun u1 hu1 => ?_
      rw [MonoidHom.mem_ker] at hu1 ⊢
      obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop_cd u1.val.val 1
      have hkc : Nat.Coprime k χ.conductor := by
        have : (k : ZMod χ.conductor) = (u1 : ZMod χ.conductor) := by
          rw [← ZMod.natCast_zmod_val (u1 : ZMod χ.conductor), ZMod.natCast_eq_natCast_iff]
          exact hk1
        rw [← ZMod.isUnit_iff_coprime, this]
        exact u1.isUnit
      have hkd : Nat.Coprime k d := by
        rw [← ZMod.isUnit_iff_coprime, zmod_eq_one_of_nat_cast hk2]
        exact isUnit_one
      let u := ZMod.unitOfCoprime k (hkc.mul_right hkd)
      have hum0 : k ≡ 1 [MOD m0] := by
        have hu1_m0 : (ZMod.castHom hm0_dvd_c (ZMod m0) (u1 : ZMod χ.conductor)) = 1 := by
          have := congrArg Units.val hu1
          simpa [ZMod.unitsMap_def] using this
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
        calc
          (k : ZMod m0) = ZMod.castHom hm0_dvd_c (ZMod m0) (k : ZMod χ.conductor) := by
            simp
          _ = ZMod.castHom hm0_dvd_c (ZMod m0) (u1 : ZMod χ.conductor) := by
            congr 1
            rw [← ZMod.natCast_zmod_val (u1 : ZMod χ.conductor), ZMod.natCast_eq_natCast_iff]
            exact hk1
          _ = 1 := hu1_m0
      have hk_mod_M : k ≡ 1 [MOD M] := by
        have hd_dvd_km : (d : ℤ) ∣ (k : ℤ) - 1 := by
          have hk2' : (1 : ℤ) ≡ (k : ℤ) [ZMOD d] := Int.natCast_modEq_iff.mpr hk2.symm
          exact Int.modEq_iff_dvd.mp hk2'
        have hm0_dvd_km : (m0 : ℤ) ∣ (k : ℤ) - 1 := by
          have hum0' : (1 : ℤ) ≡ (k : ℤ) [ZMOD m0] := Int.natCast_modEq_iff.mpr hum0.symm
          exact Int.modEq_iff_dvd.mp hum0'
        have hM_dvd_km : (M : ℤ) ∣ (k : ℤ) - 1 := by
          rw [hm0_eq, Nat.cast_mul]
          exact (Nat.isCoprime_iff_coprime.mpr hcop_m0d.symm).mul_dvd hd_dvd_km hm0_dvd_km
        exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hM_dvd_km)).symm
      have hum : ZMod.unitsMap hM_dvd u = 1 := by
        rw [Units.ext_iff, ZMod.unitsMap_val, Units.val_one, ZMod.coe_unitOfCoprime,
          ZMod.cast_natCast hM_dvd]
        exact zmod_eq_one_of_nat_cast hk_mod_M
      have hpt1 : primTwist q0 d χ (u : ZMod (χ.conductor * d)) = 1 := by
        rcases hfac with ⟨_, χ0, hχ0⟩
        have hval : ((u : ZMod (χ.conductor * d)).cast : ZMod M) = 1 := by
          simpa [ZMod.unitsMap_val] using congrArg Units.val hum
        rw [hχ0, DirichletCharacter.changeLevel_eq_cast_of_dvd]
        change χ0 ((u : ZMod (χ.conductor * d)).cast : ZMod M) = 1
        rw [hval, MulChar.map_one]
      have hu_c : ((u : ZMod (χ.conductor * d)).cast : ZMod χ.conductor) = u1 := by
        change ZMod.castHom (Nat.dvd_mul_right χ.conductor d) (ZMod χ.conductor)
          (u : ZMod (χ.conductor * d)) = u1
        rw [ZMod.coe_unitOfCoprime, map_natCast, ← ZMod.natCast_zmod_val (u1 : ZMod χ.conductor),
          ZMod.natCast_eq_natCast_iff]
        exact hk1
      have hu_d' : ((u : ZMod (χ.conductor * d)).cast : ZMod d) = 1 := by
        change ZMod.castHom (Nat.dvd_mul_left d χ.conductor) (ZMod d)
          (u : ZMod (χ.conductor * d)) = 1
        rw [ZMod.coe_unitOfCoprime, map_natCast, zmod_eq_one_of_nat_cast hk2]
      have hpt2 : primTwist q0 d χ (u : ZMod (χ.conductor * d)) = χ.primitiveCharacter u1 := by
        unfold primTwist
        rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
          DirichletCharacter.changeLevel_eq_cast_of_dvd]
        change χ.primitiveCharacter ((u : ZMod (χ.conductor * d)).cast : ZMod χ.conductor) *
          legendreDirichletChar d ((u : ZMod (χ.conductor * d)).cast : ZMod d) = _
        rw [hu_c, hu_d', MulChar.map_one, mul_one]
      exact Units.ext (hpt2.symm.trans hpt1)
    have hcd_le : χ.primitiveCharacter.conductor ≤ m0 :=
      Nat.sInf_le hfac_prim
    have hprim : χ.primitiveCharacter.conductor = χ.conductor :=
      χ.primitiveCharacter_isPrimitive
    rw [hprim] at hcd_le
    have hm0_eq' : m0 = χ.conductor :=
      le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne χ.conductor)) hm0_dvd_c) hcd_le
    rw [hm0_eq, hm0_eq']
    exact dvd_mul_left _ _
  exact hcop_cd.lcm_eq_mul ▸ Nat.lcm_dvd hc_dvd_M hd_dvd_M

lemma primTwist_one_lt_level {q0 d : ℕ} [NeZero q0] [Fact d.Prime]
    (χ : DirichletCharacter ℂ q0) : 1 < χ.conductor * d := by
  have hd : 1 < d := (Fact.out : d.Prime).one_lt
  have hc : 1 ≤ χ.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
  nlinarith

lemma primTwist_ne_one {q0 d : ℕ} [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) (χ : DirichletCharacter ℂ q0) :
    letI : NeZero (χ.conductor * d) :=
      ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
    primTwist q0 d χ ≠ 1 := by
  have : NeZero (χ.conductor * d) :=
    ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
  intro h1
  have hprim := primTwist_isPrimitive hd2 hcop χ
  rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
  have h1lt := primTwist_one_lt_level (q0 := q0) (d := d) χ
  omega

theorem LFunction_twistChar_eq_zero_iff_primTwist {q0 d : ℕ} [NeZero q0] [Fact d.Prime]
    (hd2 : d ≠ 2) (hcop : Nat.Coprime d q0) (χ : DirichletCharacter ℂ q0) {s : ℂ} (hs : 0 < s.re) :
    letI : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
    letI : NeZero (χ.conductor * d) :=
      ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
    DirichletCharacter.LFunction (twistChar q0 d χ) s = 0 ↔
      DirichletCharacter.LFunction (primTwist q0 d χ) s = 0 := by
  have : NeZero (q0 * d) := ⟨mul_ne_zero (NeZero.ne q0) (Fact.out : d.Prime).ne_zero⟩
  have : NeZero (χ.conductor * d) :=
    ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) (Fact.out : d.Prime).ne_zero⟩
  rw [twistChar_eq_changeLevel_primTwist χ]
  have hprim_ne := primTwist_ne_one hd2 hcop χ
  have hch := DirichletCharacter.LFunction_changeLevel
    (mul_dvd_mul χ.conductor_dvd_level (dvd_refl d)) (primTwist q0 d χ) (Or.inl hprim_ne) (s := s)
  rw [hch, mul_eq_zero]
  constructor
  · rintro (hL | hprod)
    · exact hL
    · exfalso
      rw [Finset.prod_eq_zero_iff] at hprod
      rcases hprod with ⟨p, hp, hfac⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hnorm_lt : ‖primTwist q0 d χ p * (p : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
        have hψ_le : ‖primTwist q0 d χ p‖ ≤ 1 := (primTwist q0 d χ).norm_le_one p
        have hp_lt : (p : ℝ) ^ (-s.re) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_neg_iff_pos.mpr hs)
        exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hψ_le).trans_lt hp_lt
      have : ‖(1 : ℂ)‖ = ‖primTwist q0 d χ p * (p : ℂ) ^ (-s)‖ := by
        rw [sub_eq_zero.mp hfac]
      rw [norm_one] at this
      linarith
  · intro hL; exact Or.inl hL

lemma legendreDirichletChar_neg_one_of_mod_eight {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 7) :
    legendreDirichletChar d (-1 : ZMod d) = -1 := by
  have hd : d.Prime := Fact.out
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]; omega
  have h1 : ((-1 : ℤ) : ZMod d) = (-1 : ZMod d) := by push_cast; rfl
  rw [← h1, legendreDirichletChar_apply_int]
  have hj := ZMod.χ₄_nat_three_mod_four (n := d) (by omega)
  have hleg : legendreSym d (-1 : ℤ) = ZMod.χ₄ d := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.at_neg_one hd_odd]
  rw [hleg, hj]
  norm_num

lemma primTwist_parity_eq {q0 d0 d : ℕ} (hmod : LiuModulusHyp q0 d0) [NeZero q0]
    (hdP : d ∈ LiuPrimeClass q0 d0) (χ : DirichletCharacter ℂ q0) :
    letI : Fact d.Prime := ⟨hdP.1⟩
    letI : NeZero (χ.conductor * d) :=
      ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hdP.1.ne_zero⟩
    (if (primTwist q0 d χ).Even then 0 else 1) = if χ.Even then 1 else 0 := by
  have : Fact d.Prime := ⟨hdP.1⟩
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have : NeZero (χ.conductor * d) :=
    ⟨mul_ne_zero (DirichletCharacter.conductor_ne_zero χ) hdP.1.ne_zero⟩
  have hd8 := liuPrimeClass_mod_eight hmod hdP
  have hleg : legendreDirichletChar d (-1 : ZMod d) = -1 :=
    legendreDirichletChar_neg_one_of_mod_eight hd8
  have hneg1 : primTwist q0 d χ (-1 : ZMod (χ.conductor * d)) = -χ (-1 : ZMod q0) := by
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
    rw [show ((-1 : ℤ) : ZMod d) = (-1 : ZMod d) by push_cast; rfl, h1, hleg]
    ring
  rcases χ.even_or_odd with hE | hO
  · have hE_val : χ (-1 : ZMod q0) = 1 := hE
    have hO_tw : (primTwist q0 d χ).Odd := by
      rw [DirichletCharacter.Odd, hneg1, hE_val]
    simp only [hE, hO_tw.not_even, ↓reduceIte]
  · have hO_val : χ (-1 : ZMod q0) = -1 := hO
    have hE_tw : (primTwist q0 d χ).Even := by
      rw [DirichletCharacter.Even, hneg1, hO_val, neg_neg]
    simp only [hE_tw, hO.not_even, ↓reduceIte]

/-! ### 2. Primitive Gauss Sum Magnitude and Root Number Norm -/

lemma stdAddChar_apply_int_div (Q : ℕ) [NeZero Q] (k : ZMod Q) (n : ℤ) :
    ((stdAddChar : AddChar (ZMod Q) ℂ) ((n : ZMod Q) * k) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) * (n : ℝ) / Q) := by
  have hQ : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  rw [stdAddChar_apply]
  have h := ZMod.toCircle_intCast (N := Q) (n * k.val)
  conv_rhs at h => rw [Int.cast_mul, Int.cast_natCast]
  have hcast : ((n * (k.val : ℤ) : ℤ) : ZMod Q) = (n : ZMod Q) * k := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast] at h
  rw [h]
  congr 1
  push_cast
  ring

private lemma norm_dirichletChar_of_isUnit {Q : ℕ} (χ : DirichletCharacter ℂ Q)
    {a : ZMod Q} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  rcases ha with ⟨u, rfl⟩
  have h1 : ‖χ u‖ * ‖χ (u⁻¹ : (ZMod Q)ˣ)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  exact le_antisymm (χ.norm_le_one _) (by
    nlinarith [χ.norm_le_one (u⁻¹ : (ZMod Q)ˣ), norm_nonneg (χ u)])

theorem norm_gaussSum_sq_of_isPrimitive {Q : ℕ} [NeZero Q] {ψ : DirichletCharacter ℂ Q}
    (hψ : ψ.IsPrimitive) :
    ‖gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ)‖ ^ 2 = (Q : ℝ) := by
  have hφ_pos : (0 : ℝ) < (Nat.totient Q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q)))
  have hcard_units : (Finset.univ.filter (fun a : ZMod Q => IsUnit a)).card = Nat.totient Q := by
    rw [← ZMod.card_units_eq_totient, ← Finset.card_univ]
    refine (Finset.card_bij (fun (u : (ZMod Q)ˣ) _ => (u : ZMod Q))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h => Units.ext h) ?_).symm
    intro a ha
    exact ⟨(Finset.mem_filter.mp ha).2.unit, Finset.mem_univ _, rfl⟩
  have h_sum1 : ∑ a : ZMod Q, ‖gaussSum ψ ((stdAddChar : AddChar (ZMod Q) ℂ).mulShift a)‖ ^ 2 =
      (Nat.totient Q : ℝ) * ‖gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ)‖ ^ 2 := by
    have hterm : ∀ a : ZMod Q,
        ‖gaussSum ψ ((stdAddChar : AddChar (ZMod Q) ℂ).mulShift a)‖ ^ 2 =
          if IsUnit a then ‖gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ)‖ ^ 2 else 0 := by
      intro a
      rw [_root_.gaussSum_mulShift_of_isPrimitive (stdAddChar : AddChar (ZMod Q) ℂ) hψ a,
        norm_mul, mul_pow]
      by_cases ha : IsUnit a
      · have hψ1 : ‖ψ⁻¹ a‖ = 1 := norm_dirichletChar_of_isUnit ψ⁻¹ ha
        simp [ha, hψ1]
      · simp [ha, MulChar.map_nonunit _ ha]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_units]
  have h_sum2 : (∑ a : ZMod Q, ‖gaussSum ψ ((stdAddChar : AddChar (ZMod Q) ℂ).mulShift a)‖ ^ 2 : ℂ) =
      ((Q : ℝ) * (Nat.totient Q : ℝ) : ℂ) := by
    have h_ns : ∀ a : ZMod Q,
        (‖gaussSum ψ ((stdAddChar : AddChar (ZMod Q) ℂ).mulShift a)‖ : ℂ) ^ 2 =
          gaussSum ψ ((stdAddChar : AddChar (ZMod Q) ℂ).mulShift a) *
            starRingEnd ℂ (gaussSum ψ ((stdAddChar : AddChar (ZMod Q) ℂ).mulShift a)) := fun a => by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    push_cast
    simp_rw [h_ns, gaussSum, AddChar.mulShift_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_swap :
        (∑ x : ZMod Q, ∑ a : ZMod Q, ∑ y : ZMod Q,
          ψ x * (stdAddChar : AddChar (ZMod Q) ℂ) (a * x) *
            (starRingEnd ℂ (ψ y) * starRingEnd ℂ ((stdAddChar : AddChar (ZMod Q) ℂ) (a * y)))) =
        ∑ x : ZMod Q, ∑ y : ZMod Q, (ψ x * starRingEnd ℂ (ψ y)) *
          ∑ a : ZMod Q, (stdAddChar : AddChar (ZMod Q) ℂ) (a * (x - y)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hst : starRingEnd ℂ ((stdAddChar : AddChar (ZMod Q) ℂ) (a * y)) =
          (stdAddChar : AddChar (ZMod Q) ℂ) (-(a * y)) := by
        simpa using AddChar.starComp_apply
          (by simp [ringChar_zmod_n, Nat.pos_of_ne_zero (NeZero.ne Q)] : 0 < ringChar (ZMod Q)) (a * y)
      rw [hst]
      have hadd : (stdAddChar : AddChar (ZMod Q) ℂ) (a * x) *
          (stdAddChar : AddChar (ZMod Q) ℂ) (-(a * y)) =
          (stdAddChar : AddChar (ZMod Q) ℂ) (a * (x - y)) := by
        rw [← map_add_eq_mul, mul_sub, sub_eq_add_neg]
      calc
        ψ x * (stdAddChar : AddChar (ZMod Q) ℂ) (a * x) *
            (starRingEnd ℂ (ψ y) * (stdAddChar : AddChar (ZMod Q) ℂ) (-(a * y)))
            = ψ x * starRingEnd ℂ (ψ y) *
                ((stdAddChar : AddChar (ZMod Q) ℂ) (a * x) *
                  (stdAddChar : AddChar (ZMod Q) ℂ) (-(a * y))) := by ring
        _ = ψ x * starRingEnd ℂ (ψ y) * (stdAddChar : AddChar (ZMod Q) ℂ) (a * (x - y)) := by
            rw [hadd]
    rw [h_swap]
    have hprim_e : (stdAddChar : AddChar (ZMod Q) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar Q
    have h_orth : ∀ x y : ZMod Q,
        (∑ a : ZMod Q, (stdAddChar : AddChar (ZMod Q) ℂ) (a * (x - y))) =
          if x = y then (Q : ℂ) else 0 := by
      intro x y
      simp only [AddChar.sum_mulShift (x - y) hprim_e, sub_eq_zero, ZMod.card,
        apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero]
    simp_rw [h_orth, mul_ite, mul_zero]
    have hdiag : (∑ x : ZMod Q, ∑ y : ZMod Q, if x = y then ψ x * starRingEnd ℂ (ψ y) * Q else 0) =
        (Q : ℂ) * ∑ x : ZMod Q, (‖ψ x‖ : ℂ) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      ring
    rw [hdiag]
    have hunit_sum : ∑ x : ZMod Q, ‖ψ x‖ ^ 2 = (Nat.totient Q : ℝ) := by
      have hterm : ∀ x : ZMod Q, ‖ψ x‖ ^ 2 = if IsUnit x then 1 else 0 := fun x => by
        by_cases hx : IsUnit x
        · simp [hx, norm_dirichletChar_of_isUnit ψ hx]
        · simp [hx, MulChar.map_nonunit _ hx]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, hcard_units]
    have hunit_sum_c := congrArg (Complex.ofReal : ℝ → ℂ) hunit_sum
    push_cast at hunit_sum_c
    rw [hunit_sum_c]
  have h_real : (Nat.totient Q : ℝ) * ‖gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ)‖ ^ 2 =
      (Q : ℝ) * (Nat.totient Q : ℝ) := by
    have h_sum1_c := congrArg (Complex.ofReal : ℝ → ℂ) h_sum1
    push_cast at h_sum1_c
    have h' : (((Nat.totient Q : ℝ) *
        ‖gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ((Q : ℝ) * (Nat.totient Q : ℝ) : ℂ) := by
      push_cast
      rw [← h_sum1_c]
      exact h_sum2
    exact Complex.ofReal_inj.mp (h'.trans (Complex.ofReal_mul (Q : ℝ) (Nat.totient Q : ℝ)).symm)
  nlinarith

theorem norm_rootNumber_of_isPrimitive {Q : ℕ} [NeZero Q] {ψ : DirichletCharacter ℂ Q}
    (hψ : ψ.IsPrimitive) :
    ‖DirichletCharacter.rootNumber ψ‖ = 1 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  rw [DirichletCharacter.rootNumber, norm_div, norm_div]
  have hI : ‖(Complex.I : ℂ) ^ (if ψ.Even then 0 else 1)‖ = 1 := by
    rw [norm_pow, Complex.norm_I, one_pow]
  have hQpow : ‖(Q : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (Q : ℝ) := by
    rw [show (Q : ℂ) = ((Q : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hQ_pos]
    simp [Real.sqrt_eq_rpow]
  have hg : ‖gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ)‖ = Real.sqrt (Q : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_gaussSum_sq_of_isPrimitive hψ]
  rw [hI, div_one, hQpow, hg, div_self (Real.sqrt_pos.mpr hQ_pos).ne']

/-! ### 3. Theta Functional Equation, `K(s)` Strip Bounds, and Three-Lines Lower Bound -/

/-- Liu's theta series (`§46.2`, p. 548):
`θ_a(y) = y^{1/2} ∑_{n ≥ 1} a(n) (ny)^j exp(-π (ny)^2)`. -/
def liuTheta (a : ℕ → ℂ) (j : ℕ) (y : ℝ) : ℂ :=
  if 0 < y then
    (y : ℂ) ^ (1 / 2 : ℂ) *
      ∑' n : ℕ, if n = 0 then 0 else a n * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
        Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)
  else 0

/-- Liu's half-gamma factor (`§46.2`, p. 548):
`Γ_j(s) = π^{-(s+j)/2} Γ((s+j)/2) / 2 = Gammaℝ (s + j) / 2`. -/
def liuGamma (j : ℕ) (s : ℂ) : ℂ :=
  Complex.Gammaℝ (s + (j : ℂ)) / 2

/-- Truncated reciprocal Mellin integral `M(s) = ∫_{1/T_an}^∞ θ_{μψ}(y) y^{s - 1/2} dy/y`. -/
def liuM (Q : ℕ) (ψ : DirichletCharacter ℂ Q) (T_an : ℝ) (s : ℂ) : ℂ :=
  ∫ y in Set.Ioi (T_an⁻¹),
    liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n)
      (if ψ.Even then 0 else 1) y * (y : ℂ) ^ (s - 1 / 2) * (y⁻¹ : ℂ)

/-- Auxiliary holomorphic function `K(s) = Γ_j(s) L(s, ψ) M(s) - Γ_j(s)^2` (`§46.2`, p. 548). -/
def liuK (Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q) (T_an : ℝ) (s : ℂ) : ℂ :=
  let j := if ψ.Even then 0 else 1
  liuGamma j s * DirichletCharacter.LFunction ψ s * liuM Q ψ T_an s - liuGamma j s ^ 2

/-- Liu's integrated theta norm `J_ψ(T_an) = ∫_{1/T_an}^∞ (‖θ_ψ(y)‖ + ‖θ_{μψ}(y)‖) dy/y`. -/
def liuJ (Q : ℕ) (ψ : DirichletCharacter ℂ Q) (T_an : ℝ) : ℝ :=
  let j := if ψ.Even then 0 else 1
  ∫ y in Set.Ioi (T_an⁻¹),
    (‖liuTheta (fun n => ψ n) j y‖ +
      ‖liuTheta (fun n => (ArithmeticFunction.moebius n : ℂ) * ψ n) j y‖) * y⁻¹

private lemma summable_liuTheta_terms {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (j : ℕ)
    {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ =>
      if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
        Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) := by
  have hc : 0 < Real.pi * y ^ 2 := by positivity
  have hpoly : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n : ℝ) ^ j * Real.exp (-(Real.pi * y ^ 2 / 2) * n) ≤ C := by
    have hc2 : 0 < Real.pi * y ^ 2 / 2 := by positivity
    have hlim : Tendsto (fun t : ℝ => t ^ j * Real.exp (-(Real.pi * y ^ 2 / 2) * t)) atTop (𝓝 0) := by
      have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
        (tendsto_id.const_mul_atTop hc2)
      have hlim' : Tendsto (fun t : ℝ => (Real.pi * y ^ 2 / 2) ^ j * t ^ j *
          Real.exp (-(Real.pi * y ^ 2 / 2) * t) / (Real.pi * y ^ 2 / 2) ^ j) atTop (𝓝 (0 / _)) :=
        (hbase.congr fun t => by simp [mul_pow, mul_assoc]).div_const _
      rw [zero_div] at hlim'
      exact hlim'.congr fun t => by field_simp [hc2.ne']
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine ⟨max 1 (∑ k ∈ Finset.range (Nat.ceil M + 1),
        (k : ℝ) ^ j * Real.exp (-(Real.pi * y ^ 2 / 2) * k)), by positivity, fun n => ?_⟩
    by_cases hn : (n : ℝ) ≥ M
    · have h1 := hM (n : ℝ) hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1.le.trans (le_max_left _ _)
    · push Not at hn
      have hk' : n < Nat.ceil M + 1 := by
        by_contra hge
        have h1 : (Nat.ceil M + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_not_lt hge
        have h2 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
        linarith
      exact (Finset.single_le_sum (fun _ _ => by positivity : ∀ k ∈ Finset.range (Nat.ceil M + 1),
        (0 : ℝ) ≤ (k : ℝ) ^ j * Real.exp (-(Real.pi * y ^ 2 / 2) * k))
        (Finset.mem_range.mpr hk')).trans (le_max_right _ _)
  rcases hpoly with ⟨C, hC, hC_bd⟩
  have hgeom : Summable (fun n : ℕ => (C * y ^ j) * Real.exp (-(Real.pi * y ^ 2 / 2) * n)) := by
    have hr_pos : 0 ≤ Real.exp (-(Real.pi * y ^ 2 / 2)) := (Real.exp_pos _).le
    have hr_lt : Real.exp (-(Real.pi * y ^ 2 / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith : -(Real.pi * y ^ 2 / 2) < 0)
    have hs := (summable_geometric_of_lt_one hr_pos hr_lt).mul_left (C * y ^ j)
    refine hs.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 2; ring
  refine Summable.of_norm_bounded hgeom fun n => ?_
  by_cases hn : n = 0
  · simp [hn]; positivity
  · simp only [hn, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) * y)]
    have hexp : ‖Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)‖ =
        Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by
      rw [show (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) = (((-Real.pi * ((n : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
    rw [hexp]
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      nlinarith
    have hexp_le : Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) ≤
        Real.exp (-(Real.pi * y ^ 2 / 2) * n) * Real.exp (-(Real.pi * y ^ 2 / 2) * n) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    calc
      ‖a n‖ * ((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)
          ≤ 1 * ((n : ℝ) ^ j * y ^ j) *
              (Real.exp (-(Real.pi * y ^ 2 / 2) * n) * Real.exp (-(Real.pi * y ^ 2 / 2) * n)) := by
            rw [mul_pow]
            gcongr
            exact ha n
      _ = ((n : ℝ) ^ j * Real.exp (-(Real.pi * y ^ 2 / 2) * n)) * y ^ j *
            Real.exp (-(Real.pi * y ^ 2 / 2) * n) := by ring
      _ ≤ (C * y ^ j) * Real.exp (-(Real.pi * y ^ 2 / 2) * n) := by
            gcongr; exact hC_bd n

lemma star_liuTheta {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (j : ℕ) (y : ℝ) :
    star (liuTheta (fun n => ψ n) j y) = liuTheta (fun n => ψ⁻¹ n) j y := by
  by_cases hy : 0 < y
  · unfold liuTheta
    simp only [hy, ↓reduceIte, star_mul']
    congr 1
    · have hyh : (y : ℂ) ^ (1 / 2 : ℂ) = (((y ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_cpow hy.le]
        congr 1; norm_num
      rw [hyh, Complex.star_def, Complex.conj_ofReal]
    · simp only [Complex.star_def, Complex.conj_tsum]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, map_mul, map_pow]
        have h1 : starRingEnd ℂ (ψ n) = ψ⁻¹ n := by
          by_cases hu : IsUnit (n : ZMod Q)
          · have hn1 : ‖ψ n‖ = 1 := norm_dirichletChar_of_isUnit ψ hu
            have hinv : ψ⁻¹ (n : ZMod Q) = (ψ (n : ZMod Q))⁻¹ :=
              eq_inv_of_mul_eq_one_left (by rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu])
            rw [hinv, Complex.inv_eq_conj hn1]
          · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, _root_.map_zero]
        have h2 : starRingEnd ℂ (((n : ℝ) * y : ℝ) : ℂ) = (((n : ℝ) * y : ℝ) : ℂ) :=
          Complex.conj_ofReal _
        have h3 : starRingEnd ℂ (Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)) =
            Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) := by
          rw [show (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) =
            (((-Real.pi * ((n : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring, ← Complex.exp_conj,
            Complex.conj_ofReal]
        rw [h1, h2, h3]
  · simp [liuTheta, hy]

lemma norm_liuTheta_eq_inv {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (j : ℕ) (y : ℝ) :
    ‖liuTheta (fun n => ψ⁻¹ n) j y‖ = ‖liuTheta (fun n => ψ n) j y‖ := by
  rw [← star_liuTheta, norm_star]

lemma liuTheta_pos_re_decay {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    {y : ℝ} (hy : 1 ≤ y) :
    ‖liuTheta a j y‖ ≤ 4 * y ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * y ^ 2 / 2) := by
  have hy0 : 0 < y := by linarith
  have hsum := summable_liuTheta_terms ha j hy0
  unfold liuTheta
  simp only [hy0, ↓reduceIte]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
    show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num]
  have hg : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else
      y * Real.exp (-Real.pi * y ^ 2 / 2) * (Real.exp (-(1 : ℝ))) ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-(1 : ℝ)) < 0))).mul_left
      (y * Real.exp (-Real.pi * y ^ 2 / 2))).congr fun n => ?_
    simp
  have hts :
      ‖∑' n : ℕ, (if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
        Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2))‖ ≤
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          y * Real.exp (-Real.pi * y ^ 2 / 2) * (Real.exp (-(1 : ℝ))) ^ (n - 1) := by
    refine (norm_tsum_le_tsum_norm hsum.norm).trans (hsum.norm.tsum_le_tsum (fun n => ?_) hg)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) * y)]
      have hexp : ‖Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)‖ =
          Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by
        rw [show (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) = (((-Real.pi * ((n : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.norm_exp, Complex.ofReal_re]
      rw [hexp]
      have hj_le : ((n : ℝ) * y) ^ j ≤ (n : ℝ) * y := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
        · simp; exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.pos_of_ne_zero hn) hy
        · simp
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hsub_exp : (n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) ≤
          Real.exp (-Real.pi * y ^ 2 / 2) * (Real.exp (-(1 : ℝ))) ^ (n - 1) := by
        have h1 : (n : ℝ) = 1 + ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hn), Nat.cast_one]; ring
        have h2 : (n : ℝ) ≤ Real.exp (n - 1 : ℕ) := by
          have := Real.add_one_le_exp ((n - 1 : ℕ) : ℝ)
          linarith
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        calc
          (n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)
              ≤ Real.exp ((n - 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.exp (((n - 1 : ℕ) : ℝ) - Real.pi * ((n : ℝ) * y) ^ 2) := by
                rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-Real.pi * y ^ 2 / 2 + ((n - 1 : ℕ) : ℝ) * -(1 : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have hnsq : 1 + 2 * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
                  have h' : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
                    rw [Nat.cast_sub (Nat.pos_of_ne_zero hn), Nat.cast_one]; ring
                  rw [h']; nlinarith
                have hpi_y : 2 ≤ Real.pi * y ^ 2 := by nlinarith [Real.two_le_pi, sq_nonneg (y - 1)]
                nlinarith [Real.pi_pos]
      calc
        ‖a n‖ * ((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)
            ≤ 1 * ((n : ℝ) * y) * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by
              gcongr; exact ha n
        _ = y * ((n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)) := by ring
        _ ≤ y * (Real.exp (-Real.pi * y ^ 2 / 2) * (Real.exp (-(1 : ℝ))) ^ (n - 1)) :=
              mul_le_mul_of_nonneg_left hsub_exp hy0.le
        _ = y * Real.exp (-Real.pi * y ^ 2 / 2) * (Real.exp (-(1 : ℝ))) ^ (n - 1) := by ring
  have hsum_val : (∑' n : ℕ, if n = 0 then (0 : ℝ) else
      y * Real.exp (-Real.pi * y ^ 2 / 2) * (Real.exp (-(1 : ℝ))) ^ (n - 1)) =
      y * Real.exp (-Real.pi * y ^ 2 / 2) * (1 - Real.exp (-(1 : ℝ)))⁻¹ := by
    have h0add := hg.tsum_eq_zero_add
    rw [h0add]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-(1 : ℝ)) < 0))]
  have hinv_le : (1 - Real.exp (-(1 : ℝ)))⁻¹ ≤ 4 := by
    have h_exp : Real.exp (-(1 : ℝ)) ≤ (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  have hy_pow : y ^ (1 / 2 : ℝ) * y = y ^ (3 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one y]
    rw [← Real.rpow_add hy0]
    congr 1; norm_num
  calc
    y ^ ((1 : ℝ) / 2) * ‖∑' n : ℕ, _‖
        ≤ y ^ (1 / 2 : ℝ) * (y * Real.exp (-Real.pi * y ^ 2 / 2) * 4) := by
          gcongr
          calc
            ‖∑' n : ℕ, _‖ ≤ y * Real.exp (-Real.pi * y ^ 2 / 2) * (1 - Real.exp (-(1 : ℝ)))⁻¹ :=
              hts.trans_eq hsum_val
            _ ≤ y * Real.exp (-Real.pi * y ^ 2 / 2) * 4 := by gcongr
    _ = 4 * (y ^ (1 / 2 : ℝ) * y) * Real.exp (-Real.pi * y ^ 2 / 2) := by ring
    _ = 4 * y ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * y ^ 2 / 2) := by rw [hy_pow]

lemma liuTheta_small_y_bound {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {j : ℕ} (hj : j ≤ 1)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ‖liuTheta a j y‖ ≤ 2 * y ^ (-1 / 2 : ℝ) := by
  have hsum := summable_liuTheta_terms ha j hy0
  unfold liuTheta
  simp only [hy0, ↓reduceIte]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
    show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num]
  let N : ℕ := ⌊y⁻¹⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (one_le_inv₀ hy0 |>.mpr hy1)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  let term : ℕ → ℝ := fun n =>
    if n = 0 then 0 else ((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)
  have hterm_sum : Summable term := by
    refine Summable.of_nonneg_of_le (fun n => by dsimp [term]; split_ifs <;> positivity)
      (fun n => ?_) (summable_liuTheta_terms (fun _ => by norm_num : ∀ n : ℕ, ‖(1 : ℂ)‖ ≤ 1) j hy0).norm
    by_cases hn : n = 0
    · simp [term, hn]
    · dsimp [term]
      simp only [hn, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) * y)]
      rw [show (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) = (((-Real.pi * ((n : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re, norm_one, one_mul]
  have h_sum_le : ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else a n * (((n : ℝ) * y : ℝ) : ℂ) ^ j *
      Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)‖ ≤ ∑' n : ℕ, term n := by
    refine (norm_tsum_le_tsum_norm hsum.norm).trans (hsum.norm.tsum_le_tsum (fun n => ?_) hterm_sum)
    by_cases hn : n = 0
    · simp [term, hn]
    · dsimp [term]
      simp only [hn, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) * y)]
      have hexp : ‖Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)‖ =
          Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by
        rw [show (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2) = (((-Real.pi * ((n : ℝ) * y) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.norm_exp, Complex.ofReal_re]
      rw [hexp]
      calc
        ‖a n‖ * ((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2)
            ≤ 1 * ((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by
              gcongr; exact ha n
        _ = ((n : ℝ) * y) ^ j * Real.exp (-Real.pi * ((n : ℝ) * y) ^ 2) := by rw [one_mul]
  have hsplit := hterm_sum.sum_add_tsum_nat_add (N + 1)
  have hhead : ∑ n ∈ Finset.range (N + 1), term n ≤ y⁻¹ := by
    have hle1 : ∀ n ∈ Finset.range (N + 1), term n ≤ if n = 0 then 0 else 1 := by
      intro n _
      dsimp [term]
      split_ifs with hn
      · exact le_rfl
      · set x : ℝ := (n : ℝ) * y
        have hx0 : 0 ≤ x := by positivity
        rcases le_or_gt x 1 with hx1 | hx1
        · calc
            x ^ j * Real.exp (-Real.pi * x ^ 2) ≤ 1 * 1 := by
              gcongr
              · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simp [hx1]
              · exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
            _ = 1 := one_mul 1
        · have hx_j : x ^ j ≤ x := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simp [hx1.le]
          have hexp_ge : x ≤ Real.exp (Real.pi * x ^ 2) := by
            have h1 := Real.add_one_le_exp (Real.pi * x ^ 2)
            have h2 : 1 ≤ Real.pi * x := by nlinarith [Real.two_le_pi]
            nlinarith
          rw [show -Real.pi * x ^ 2 = -(Real.pi * x ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
          exact (div_le_one (Real.exp_pos _)).mpr (hx_j.trans hexp_ge)
    have hsplit0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    calc
      ∑ n ∈ Finset.range (N + 1), term n
          ≤ ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else 1 := Finset.sum_le_sum hle1
      _ = (N : ℝ) := by
          rw [hsplit0, Finset.sum_insert (by simp)]
          simp only [↓reduceIte, zero_add]
          rw [Finset.sum_congr rfl fun x hx =>
            ite_eq_right_iff.mpr (fun h => absurd h (by rw [Finset.mem_Icc] at hx; omega))]
          simp [Nat.card_Icc]
      _ ≤ y⁻¹ := Nat.floor_le (inv_nonneg.mpr hy0.le)
  have htail : ∑' k : ℕ, term (k + (N + 1)) ≤ y⁻¹ := by
    have hbound : ∀ k : ℕ, term (k + (N + 1)) ≤
        (1 / 2 : ℝ) * y ^ (-2 : ℝ) * ((1 / ((k + N : ℕ) : ℝ)) - 1 / ((k + N + 1 : ℕ) : ℝ)) := by
      intro k
      have hk_ne : k + (N + 1) ≠ 0 := by omega
      dsimp [term]
      set m : ℕ := k + (N + 1)
      have hm_ge : N + 1 ≤ m := by omega
      have hmy : 1 < (m : ℝ) * y := by
        have hlt : y⁻¹ < (N + 1 : ℝ) := Nat.lt_floor_add_one (y⁻¹)
        have hm_real : (N + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        calc
          1 = y⁻¹ * y := (inv_mul_cancel₀ hy0.ne').symm
          _ < (N + 1 : ℝ) * y := by gcongr
          _ ≤ (m : ℝ) * y := by gcongr
      set x : ℝ := (m : ℝ) * y
      have hexp_ge : (Real.pi * x ^ 2) ^ 2 / 2 ≤ Real.exp (Real.pi * x ^ 2) := by
        have h := Real.sum_le_exp_of_nonneg (show 0 ≤ Real.pi * x ^ 2 by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
        linarith [show 0 ≤ 1 + Real.pi * x ^ 2 by positivity]
      have hxj : x ^ j ≤ x := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simp [hmy.le]
      have hdiv : x ^ j * Real.exp (-Real.pi * x ^ 2) ≤ (1 / 2 : ℝ) * x ^ (-2 : ℝ) := by
        rw [show -Real.pi * x ^ 2 = -(Real.pi * x ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
        have hx_pos : 0 < x := by positivity
        have hpi4 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
        have hlow : 2 * x ^ 3 ≤ Real.exp (Real.pi * x ^ 2) := by
          have hx34 : x ^ 3 ≤ x ^ 4 := by
            simpa [pow_succ] using mul_le_mul_of_nonneg_left hmy.le (pow_nonneg hx_pos.le 3)
          calc
            2 * x ^ 3 ≤ 2 * x ^ 4 := by linarith
            _ = (4 * x ^ 4) / 2 := by ring
            _ ≤ (Real.pi ^ 2 * x ^ 4) / 2 := by gcongr
            _ = (Real.pi * x ^ 2) ^ 2 / 2 := by ring
            _ ≤ Real.exp (Real.pi * x ^ 2) := hexp_ge
        calc
          x ^ j / Real.exp (Real.pi * x ^ 2) ≤ x / (2 * x ^ 3) := by
            exact div_le_div₀ (by positivity) hxj (by positivity) hlow
          _ = (1 / 2 : ℝ) * x ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
            field_simp [hx_pos.ne']
      have hm_inv : (m : ℝ) ^ (-2 : ℝ) ≤ (1 / ((k + N : ℕ) : ℝ)) - 1 / ((k + N + 1 : ℕ) : ℝ) := by
        have hkn : (1 : ℝ) ≤ (k + N : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + N)
        have hk1 : (k + N + 1 : ℕ) = m := by omega
        rw [hk1, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
        have hm_eq : (m : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : m = k + N + 1)
        rw [inv_eq_one_div ((m : ℝ) ^ 2), div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hm_eq]
      have hx_split : x ^ (-2 : ℝ) = y ^ (-2 : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by
        dsimp [x]
        rw [mul_comm (m : ℝ) y, Real.mul_rpow hy0.le (by positivity)]
      calc
        x ^ j * Real.exp (-Real.pi * x ^ 2) ≤ (1 / 2 : ℝ) * x ^ (-2 : ℝ) := hdiv
        _ = (1 / 2 : ℝ) * y ^ (-2 : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by rw [hx_split]; ring
        _ ≤ (1 / 2 : ℝ) * y ^ (-2 : ℝ) *
              ((1 / ((k + N : ℕ) : ℝ)) - 1 / ((k + N + 1 : ℕ) : ℝ)) := by gcongr
    have htel : HasSum (fun k : ℕ => (1 / ((k + N : ℕ) : ℝ)) - 1 / ((k + N + 1 : ℕ) : ℝ))
        (1 / (N : ℝ)) := by
      have hlim : Tendsto (fun n : ℕ => 1 / (N : ℝ) - 1 / ((n + N : ℕ) : ℝ)) atTop
          (𝓝 (1 / (N : ℝ) - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have h_inv := tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat N))
        simpa [one_div, Function.comp_def] using h_inv
      rw [sub_zero] at hlim
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
        have h1 : (1 : ℝ) ≤ (k + N : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + N)
        have h2 : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + N ≤ k + N + 1)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) h2))]
      refine hlim.congr fun n => ?_
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hkn_eq : n + 1 + N = n + N + 1 := by omega
        rw [hkn_eq]
        ring
    have htail_sum : Summable (fun k : ℕ => term (k + (N + 1))) :=
      (summable_nat_add_iff (N + 1)).mpr hterm_sum
    have hbd_sum := htel.summable.mul_left ((1 / 2 : ℝ) * y ^ (-2 : ℝ))
    have h2y : (1 / (N : ℝ)) ≤ 2 * y := by
      have hlt : y⁻¹ < (N + 1 : ℝ) := Nat.lt_floor_add_one (y⁻¹)
      have hN2 : y⁻¹ < 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        linarith
      rw [one_div, ← _root_.one_div, div_le_iff₀ hN_pos]
      have : 1 = y⁻¹ * y := (inv_mul_cancel₀ hy0.ne').symm
      nlinarith
    have hy2 : y ^ (-2 : ℝ) * y = y⁻¹ := by
      nth_rw 2 [← Real.rpow_one y]
      rw [← Real.rpow_add hy0]
      norm_num
      exact Real.rpow_neg_one y
    calc
      ∑' k : ℕ, term (k + (N + 1))
          ≤ ∑' k : ℕ, (1 / 2 : ℝ) * y ^ (-2 : ℝ) *
              ((1 / ((k + N : ℕ) : ℝ)) - 1 / ((k + N + 1 : ℕ) : ℝ)) :=
            htail_sum.tsum_le_tsum hbound hbd_sum
      _ = (1 / 2 : ℝ) * y ^ (-2 : ℝ) * (1 / (N : ℝ)) := by rw [tsum_mul_left, htel.tsum_eq]
      _ ≤ (1 / 2 : ℝ) * y ^ (-2 : ℝ) * (2 * y) := by gcongr
      _ = y ^ (-2 : ℝ) * y := by ring
      _ = y⁻¹ := hy2
  have hy_half : y ^ ((1 : ℝ) / 2) * (2 * y⁻¹) = 2 * y ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one y]
    calc
      y ^ ((1 : ℝ) / 2) * (2 * y ^ (-1 : ℝ)) = 2 * (y ^ ((1 : ℝ) / 2) * y ^ (-1 : ℝ)) := by ring
      _ = 2 * y ^ ((1 : ℝ) / 2 + -1) := by rw [← Real.rpow_add hy0]
      _ = 2 * y ^ (-1 / 2 : ℝ) := by congr 2; norm_num
  calc
    y ^ ((1 : ℝ) / 2) * ‖∑' n : ℕ, _‖ ≤ y ^ ((1 : ℝ) / 2) * ∑' n : ℕ, term n := by gcongr
    _ = y ^ ((1 : ℝ) / 2) * (∑ n ∈ Finset.range (N + 1), term n + ∑' k : ℕ, term (k + (N + 1))) := by
          rw [← hsplit]
    _ ≤ y ^ ((1 : ℝ) / 2) * (y⁻¹ + y⁻¹) := by gcongr
    _ = y ^ ((1 : ℝ) / 2) * (2 * y⁻¹) := by ring
    _ = 2 * y ^ (-1 / 2 : ℝ) := hy_half

private def zmodIntDivEquiv (Q : ℕ) [NeZero Q] : ℤ ≃ ℤ × ZMod Q where
  toFun n := (n / Q, (n : ZMod Q))
  invFun p := (Q : ℤ) * p.1 + p.2.val
  left_inv n := by
    dsimp only
    have hval : ((n : ZMod Q).val : ℤ) = n % Q := ZMod.val_intCast n
    rw [hval, Int.mul_ediv_add_emod n (Q : ℤ)]
  right_inv p := by
    ext
    · dsimp only
      have hQ : (0 : ℤ) < Q := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
      have hv : (0 : ℤ) ≤ p.2.val ∧ (p.2.val : ℤ) < Q :=
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt p.2)⟩
      rw [add_comm, mul_comm (Q : ℤ) p.1, Int.add_mul_ediv_right _ _ hQ.ne',
        Int.ediv_eq_zero_of_lt hv.1 hv.2, zero_add]
    · simp

@[irreducible]
private def thetaZTerm {Q : ℕ} (φ : DirichletCharacter ℂ Q) (j : ℕ) (u : ℝ) (n : ℤ) : ℂ :=
  φ (n : ZMod Q) * ((n : ℝ) * u : ℂ) ^ j * Complex.exp (-Real.pi * (((n : ℝ) * u : ℝ) : ℂ) ^ 2)

private lemma thetaZTerm_apply {Q : ℕ} (φ : DirichletCharacter ℂ Q) (j : ℕ) (u : ℝ) (n : ℤ) :
    thetaZTerm φ j u n =
      φ (n : ZMod Q) * ((n : ℝ) * u : ℂ) ^ j * Complex.exp (-Real.pi * (((n : ℝ) * u : ℝ) : ℂ) ^ 2) := by
  unfold thetaZTerm; rfl

private lemma theta_cpow_scale (Q : ℕ) [NeZero Q] {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (1 / 2 : ℂ) * ((Q : ℂ) * (y : ℂ))⁻¹ =
      ((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ * (((1 / ((Q : ℝ) * y) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hy_half_nz : (y : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    simpa [Complex.cpow_eq_zero_iff] using hy_ne
  have hQ_half_nz : (Q : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    simpa [Complex.cpow_eq_zero_iff] using hQ_ne
  have h_sq_y : (y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ) ^ (1 / 2 : ℂ) = (y : ℂ) := by
    rw [← Complex.cpow_add _ _ hy_ne]; norm_num
  have h_sq_Q : (Q : ℂ) ^ (1 / 2 : ℂ) * (Q : ℂ) ^ (1 / 2 : ℂ) = (Q : ℂ) := by
    rw [← Complex.cpow_add _ _ hQ_ne]; norm_num
  have h_inv_y : (y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ)⁻¹ = ((y : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
    apply mul_left_cancel₀ ((y : ℂ) ^ (1 / 2 : ℂ) ≠ 0 |> fun _ => hy_half_nz)
    calc
      (y : ℂ) ^ (1 / 2 : ℂ) * ((y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ)⁻¹)
          = ((y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ) ^ (1 / 2 : ℂ)) * (y : ℂ)⁻¹ := by ring
      _ = (y : ℂ) * (y : ℂ)⁻¹ := by rw [h_sq_y]
      _ = 1 := mul_inv_cancel₀ hy_ne
      _ = (y : ℂ) ^ (1 / 2 : ℂ) * ((y : ℂ) ^ (1 / 2 : ℂ))⁻¹ := (mul_inv_cancel₀ hy_half_nz).symm
  have h_inv_Q : (Q : ℂ)⁻¹ = ((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ * ((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
    have h := congrArg Inv.inv h_sq_Q
    simpa [mul_inv] using h.symm
  calc
    (y : ℂ) ^ (1 / 2 : ℂ) * ((Q : ℂ) * (y : ℂ))⁻¹
        = (Q : ℂ)⁻¹ * ((y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ)⁻¹) := by rw [mul_inv]; ring
    _ = ((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ * ((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ * ((y : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
        rw [h_inv_Q, h_inv_y]
    _ = ((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ * (((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ * ((y : ℂ) ^ (1 / 2 : ℂ))⁻¹) := by ring
    _ = ((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ * (((1 / ((Q : ℝ) * y) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) := by
        rw [one_div ((Q : ℝ) * y), Complex.ofReal_inv,
          Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_ne_zero.symm),
          Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hQ_pos.le hy.le,
          Complex.ofReal_natCast, mul_inv]

private lemma liuTheta_int_tsum_eq_two_mul {Q : ℕ} [NeZero Q] (hQ : 1 < Q)
    (φ : DirichletCharacter ℂ Q) {j : ℕ} {u : ℝ}
    (hpar : φ.Even ∧ j = 0 ∨ φ.Odd ∧ j = 1) (hu : 0 < u) :
    Summable (thetaZTerm φ j u) ∧
      ∑' n : ℤ, thetaZTerm φ j u n =
        2 * ∑' n : ℕ, if n = 0 then (0 : ℂ) else thetaZTerm φ j u (n : ℤ) := by
  have ha_bd : ∀ n : ℕ, ‖φ n‖ ≤ 1 := fun n => φ.norm_le_one n
  have hnat : Summable fun n : ℕ =>
      if n = 0 then (0 : ℂ) else φ (n : ZMod Q) * (((n : ℝ) * u : ℝ) : ℂ) ^ j *
        Complex.exp (-Real.pi * (((n : ℝ) * u : ℝ) : ℂ) ^ 2) :=
    summable_liuTheta_terms ha_bd j hu
  have hpar_eq : ∀ n : ℤ, thetaZTerm φ j u (-n) = thetaZTerm φ j u n := by
    intro n
    simp only [thetaZTerm_apply]
    have hexp : (-n : ℝ) * u = -((n : ℝ) * u) := by ring
    rw [show ((-n : ℤ) : ZMod Q) = -(n : ZMod Q) by push_cast; rfl]
    rcases hpar with ⟨hE, rfl⟩ | ⟨hO, rfl⟩
    · simp [hE.eval_neg, hexp]
    · simp [hO.eval_neg, hexp]
  have h_int_sum : Summable (thetaZTerm φ j u) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat.congr (fun n => by
      simp only [thetaZTerm_apply]
      by_cases hn : n = 0
      · simp [hn, φ.map_zero' hQ.ne']
      · simp [hn]), ?_⟩
    refine (hnat.congr fun n => ?_).congr fun n => (hpar_eq (n : ℤ)).symm
    simp only [thetaZTerm_apply]
    by_cases hn : n = 0
    · simp [hn, φ.map_zero' hQ.ne']
    · simp [hn]
  refine ⟨h_int_sum, ?_⟩
  have h_split := (h_int_sum.hasSum).nat_add_neg
  have h_dbl : ∀ n : ℕ,
      thetaZTerm φ j u (n : ℤ) + thetaZTerm φ j u (-(n : ℤ)) =
        2 * (if n = 0 then (0 : ℂ) else thetaZTerm φ j u (n : ℤ)) := by
    intro n
    rw [hpar_eq (n : ℤ)]
    by_cases hn : n = 0
    · simp [thetaZTerm_apply, hn, φ.map_zero' hQ.ne']
    · simp only [hn, ↓reduceIte]; ring
  have h_split2 := h_split.congr_fun fun n => (h_dbl n).symm
  have h0 : thetaZTerm φ j u 0 = 0 := by simp [thetaZTerm_apply, φ.map_zero' hQ.ne']
  have hts := h_split2.tsum_eq
  rw [tsum_mul_left, h0, add_zero] at hts
  exact hts.symm

private lemma theta_even_kernel_decomp {Q : ℕ} [NeZero Q]
    (ψ : DirichletCharacter ℂ Q) {y : ℝ} (hy : 0 < y)
    (hsum : Summable (thetaZTerm ψ 0 y)) :
    ∑' n : ℤ, thetaZTerm ψ 0 y n =
      ∑ k : ZMod Q, ψ k * (evenKernel (ZMod.toAddCircle k) ((Q : ℝ) ^ 2 * y ^ 2) : ℂ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hQy : 0 < (Q : ℝ) ^ 2 * y ^ 2 := by positivity
  let f : ℤ → ZMod Q → ℂ := fun m k => thetaZTerm ψ 0 y ((zmodIntDivEquiv Q).symm (m, k))
  have h_prod : Summable (Function.uncurry f) :=
    ((zmodIntDivEquiv Q).symm.summable_iff.mpr hsum).congr fun ⟨_, _⟩ => rfl
  rw [← (zmodIntDivEquiv Q).symm.tsum_eq (thetaZTerm ψ 0 y)]
  rw [show (∑' p : ℤ × ZMod Q, thetaZTerm ψ 0 y ((zmodIntDivEquiv Q).symm p)) =
      ∑' p : ℤ × ZMod Q, Function.uncurry f p from rfl]
  rw [Summable.tsum_prod' h_prod fun _ => Summable.of_finite]
  simp_rw [tsum_fintype]
  have hk : ∀ k : ZMod Q,
      HasSum (fun m : ℤ => f m k)
        (ψ k * (evenKernel (ZMod.toAddCircle k) ((Q : ℝ) ^ 2 * y ^ 2) : ℂ)) := by
    intro k
    have hev := (hasSum_ofReal.mpr (HurwitzZeta.hasSum_int_evenKernel ((k.val : ℝ) / Q) hQy)).mul_left (ψ k)
    rw [ZMod.toAddCircle_apply]
    refine hev.congr_fun fun m => ?_
    have hmod : (((zmodIntDivEquiv Q).symm (m, k) : ℤ) : ZMod Q) = k := by
      dsimp only [zmodIntDivEquiv, Equiv.coe_fn_symm_mk]
      push_cast; simp
    dsimp only [f]
    rw [thetaZTerm_apply, hmod]
    dsimp only [zmodIntDivEquiv, Equiv.coe_fn_symm_mk]
    rw [pow_zero, mul_one, Complex.ofReal_exp]
    congr 2; push_cast; field_simp [hQ_ne]
  exact (hasSum_sum (fun k (_ : k ∈ Finset.univ) => hk k)).tsum_eq

private lemma theta_cos_kernel_sum {Q : ℕ} [NeZero Q]
    {ψ : DirichletCharacter ℂ Q} (hψ : ψ.IsPrimitive) {y : ℝ} (hy : 0 < y) :
    (∑ k : ZMod Q, ψ k * (evenKernel (ZMod.toAddCircle k) ((Q : ℝ) ^ 2 * y ^ 2) : ℂ)) =
      ((Q : ℂ) * y)⁻¹ * gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) *
        ∑' n : ℤ, thetaZTerm ψ⁻¹ 0 (1 / ((Q : ℝ) * y)) n := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hQy : 0 < (Q : ℝ) ^ 2 * y ^ 2 := by positivity
  have hQy_inv : 0 < 1 / ((Q : ℝ) ^ 2 * y ^ 2) := by positivity
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hQy_half : (((Q : ℝ) ^ 2 * y ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (Q : ℂ) * (y : ℂ) := by
    rw [← Complex.ofReal_cpow hQy.le, show (Q : ℝ) ^ 2 * y ^ 2 = ((Q : ℝ) * y) ^ 2 by ring,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    push_cast; rfl
  have hcos_k : ∀ k : ZMod Q,
      HasSum (fun n : ℤ => ψ k * (Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ)) *
        Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ)))))
        (ψ k * (cosKernel (ZMod.toAddCircle k) (1 / ((Q : ℝ) ^ 2 * y ^ 2)) : ℂ)) := by
    intro k
    have hc := HurwitzZeta.hasSum_int_cosKernel ((k.val : ℝ) / Q) hQy_inv
    rw [ZMod.toAddCircle_apply]
    refine (hc.mul_left (ψ k)).congr_fun fun n => ?_
    simp only [Complex.ofReal_exp]
    congr 2 <;> (congr 1; push_cast; ring)
  have h_all := hasSum_sum (fun k (_ : k ∈ Finset.univ) => hcos_k k)
  have h_feq_sum : (∑ k : ZMod Q, ψ k * (evenKernel (ZMod.toAddCircle k) ((Q : ℝ) ^ 2 * y ^ 2) : ℂ)) =
      ((Q : ℂ) * (y : ℂ))⁻¹ *
        ∑ k : ZMod Q, ψ k * (cosKernel (ZMod.toAddCircle k) (1 / ((Q : ℝ) ^ 2 * y ^ 2)) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evenKernel_functional_equation, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_cpow hQy.le, hQy_half, _root_.one_div]
    ring
  have h_inner : ∀ n : ℤ,
      (∑ k : ZMod Q, ψ k * (Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ)) *
        Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ))))) =
        gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) *
          thetaZTerm ψ⁻¹ 0 (1 / ((Q : ℝ) * y)) n := by
    intro n
    have hs : (∑ k : ZMod Q, ψ k * Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ))) =
        gaussSum ψ ((stdAddChar : AddChar (ZMod Q) ℂ).mulShift (n : ZMod Q)) := by
      unfold gaussSum
      simp only [AddChar.mulShift_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [stdAddChar_apply_int_div Q k n]
      congr 2; push_cast; ring
    have hfact : (∑ k : ZMod Q, ψ k * (Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ)) *
        Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ))))) =
        (∑ k : ZMod Q, ψ k * Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ))) *
          Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfact, hs, _root_.gaussSum_mulShift_of_isPrimitive (stdAddChar : AddChar (ZMod Q) ℂ) hψ (n : ZMod Q),
      thetaZTerm_apply]
    simp only [pow_zero, mul_one]
    have hexp_eq : Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ))) =
        Complex.exp (-Real.pi * (((n : ℝ) * (1 / ((Q : ℝ) * y)) : ℝ) : ℂ) ^ 2) := by
      congr 1; push_cast; field_simp [hQ_ne, hy_ne]
    rw [hexp_eq]; ring
  rw [h_feq_sum, ← h_all.tsum_eq]
  simp_rw [h_inner, tsum_mul_left]
  ring

private lemma liuTheta_functional_equation_even {Q : ℕ} [NeZero Q] (hQ : 1 < Q)
    {ψ : DirichletCharacter ℂ Q} (hψ : ψ.IsPrimitive) (hE : ψ.Even) {y : ℝ} (hy : 0 < y) :
    liuTheta (fun n => ψ n) 0 y =
      DirichletCharacter.rootNumber ψ *
        liuTheta (fun n => ψ⁻¹ n) 0 (1 / ((Q : ℝ) * y)) := by
  have hy_inv : 0 < 1 / ((Q : ℝ) * y) := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    positivity
  have hψiE : ψ⁻¹.Even := by
    have hneg_inv : ψ⁻¹ (-1 : ZMod Q) = (ψ (-1 : ZMod Q))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg])
    rw [DirichletCharacter.Even, hneg_inv, hE, inv_one]
  obtain ⟨hsum1, htsum1⟩ := liuTheta_int_tsum_eq_two_mul hQ ψ (Or.inl ⟨hE, rfl⟩) hy
  obtain ⟨_, htsum2⟩ := liuTheta_int_tsum_eq_two_mul hQ ψ⁻¹ (Or.inl ⟨hψiE, rfl⟩) hy_inv
  have h_main := (theta_even_kernel_decomp ψ hy hsum1).trans (theta_cos_kernel_sum hψ hy)
  set S1 : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else thetaZTerm ψ 0 y (n : ℤ)
  set S2 : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else thetaZTerm ψ⁻¹ 0 (1 / ((Q : ℝ) * y)) (n : ℤ)
  have h_tsum_eq : 2 * S1 = ((Q : ℂ) * y)⁻¹ * gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) * (2 * S2) :=
    htsum1.symm.trans (h_main.trans
      (congrArg ((((Q : ℂ) * y)⁻¹ * gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ)) * ·) htsum2))
  have h_div2 : S1 = ((Q : ℂ) * y)⁻¹ * gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) * S2 := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    calc
      2 * S1 = ((Q : ℂ) * y)⁻¹ * gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) * (2 * S2) := h_tsum_eq
      _ = 2 * (((Q : ℂ) * y)⁻¹ * gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) * S2) := by ring
  unfold liuTheta
  simp only [hy, hy_inv, ↓reduceIte]
  have hS1_eq : (∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ n * (((n : ℝ) * y : ℝ) : ℂ) ^ 0 *
      Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)) = S1 :=
    tsum_congr fun n => by by_cases hn : n = 0 <;> simp [thetaZTerm_apply, hn]
  have hS2_eq : (∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ⁻¹ n * (((n : ℝ) * (1 / ((Q : ℝ) * y)) : ℝ) : ℂ) ^ 0 *
      Complex.exp (-Real.pi * (((n : ℝ) * (1 / ((Q : ℝ) * y)) : ℝ) : ℂ) ^ 2)) = S2 :=
    tsum_congr fun n => by by_cases hn : n = 0 <;> simp [thetaZTerm_apply, hn]
  rw [hS1_eq, hS2_eq, h_div2, DirichletCharacter.rootNumber]
  simp only [hE, ↓reduceIte, pow_zero, div_one]
  calc
    (y : ℂ) ^ (1 / 2 : ℂ) * (((Q : ℂ) * y)⁻¹ * gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) * S2)
        = ((y : ℂ) ^ (1 / 2 : ℂ) * ((Q : ℂ) * y)⁻¹) *
            gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) * S2 := by ring
    _ = (((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ * (((1 / ((Q : ℝ) * y) : ℝ) : ℂ) ^ (1 / 2 : ℂ))) *
          gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) * S2 := by rw [theta_cpow_scale Q hy]
    _ = gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / (Q : ℂ) ^ (1 / 2 : ℂ) *
          ((((1 / ((Q : ℝ) * y) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * S2) := by ring

private lemma theta_odd_kernel_decomp {Q : ℕ} [NeZero Q]
    (ψ : DirichletCharacter ℂ Q) {y : ℝ} (hy : 0 < y)
    (hsum : Summable (thetaZTerm ψ 1 y)) :
    ∑' n : ℤ, thetaZTerm ψ 1 y n =
      ∑ k : ZMod Q, ψ k * ((Q : ℂ) * y) *
        (oddKernel (ZMod.toAddCircle k) ((Q : ℝ) ^ 2 * y ^ 2) : ℂ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hQy : 0 < (Q : ℝ) ^ 2 * y ^ 2 := by positivity
  let f : ℤ → ZMod Q → ℂ := fun m k => thetaZTerm ψ 1 y ((zmodIntDivEquiv Q).symm (m, k))
  have h_prod : Summable (Function.uncurry f) :=
    ((zmodIntDivEquiv Q).symm.summable_iff.mpr hsum).congr fun ⟨_, _⟩ => rfl
  rw [← (zmodIntDivEquiv Q).symm.tsum_eq (thetaZTerm ψ 1 y)]
  rw [show (∑' p : ℤ × ZMod Q, thetaZTerm ψ 1 y ((zmodIntDivEquiv Q).symm p)) =
      ∑' p : ℤ × ZMod Q, Function.uncurry f p from rfl]
  rw [Summable.tsum_prod' h_prod fun _ => Summable.of_finite]
  simp_rw [tsum_fintype]
  have hk : ∀ k : ZMod Q,
      HasSum (fun m : ℤ => f m k)
        (ψ k * ((Q : ℂ) * y) * (oddKernel (ZMod.toAddCircle k) ((Q : ℝ) ^ 2 * y ^ 2) : ℂ)) := by
    intro k
    have hodd := (hasSum_ofReal.mpr (HurwitzZeta.hasSum_int_oddKernel ((k.val : ℝ) / Q) hQy)).mul_left
      (ψ k * ((Q : ℂ) * y))
    rw [ZMod.toAddCircle_apply]
    refine hodd.congr_fun fun m => ?_
    have hmod : (((zmodIntDivEquiv Q).symm (m, k) : ℤ) : ZMod Q) = k := by
      dsimp only [zmodIntDivEquiv, Equiv.coe_fn_symm_mk]
      push_cast; simp
    dsimp only [f]
    rw [thetaZTerm_apply, hmod]
    dsimp only [zmodIntDivEquiv, Equiv.coe_fn_symm_mk]
    simp only [pow_one, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [← mul_assoc (ψ k * ((Q : ℂ) * y))]
    congr 1
    · push_cast; field_simp [hQ_ne]
    · congr 1; push_cast; field_simp [hQ_ne]
  exact (hasSum_sum (fun k (_ : k ∈ Finset.univ) => hk k)).tsum_eq

private lemma theta_sin_kernel_sum {Q : ℕ} [NeZero Q]
    {ψ : DirichletCharacter ℂ Q} (hψ : ψ.IsPrimitive) {y : ℝ} (hy : 0 < y) :
    (∑ k : ZMod Q, ψ k * ((Q : ℂ) * y) *
        (oddKernel (ZMod.toAddCircle k) ((Q : ℝ) ^ 2 * y ^ 2) : ℂ)) =
      ((Q : ℂ) * y)⁻¹ * (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I) *
        ∑' n : ℤ, thetaZTerm ψ⁻¹ 1 (1 / ((Q : ℝ) * y)) n := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hQy : 0 < (Q : ℝ) ^ 2 * y ^ 2 := by positivity
  have hQy_inv : 0 < 1 / ((Q : ℝ) ^ 2 * y ^ 2) := by positivity
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have h32 : (((Q : ℝ) ^ 2 * y ^ 2 : ℝ) : ℂ) ^ ((3 / 2 : ℝ) : ℂ) = ((Q : ℂ) * (y : ℂ)) ^ 3 := by
    rw [← Complex.ofReal_cpow hQy.le, show (Q : ℝ) ^ 2 * y ^ 2 = ((Q : ℝ) * y) ^ 2 by ring,
      ← Real.rpow_natCast_mul (by positivity : 0 ≤ (Q : ℝ) * y) 2]
    norm_num
  have hsin_k : ∀ k : ZMod Q,
      HasSum (fun n : ℤ => ψ k * (-Complex.I * (n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ)) *
        Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ)))))
        (ψ k * (sinKernel (ZMod.toAddCircle k) (1 / ((Q : ℝ) ^ 2 * y ^ 2)) : ℂ)) := by
    intro k
    have hs := HurwitzZeta.hasSum_int_sinKernel ((k.val : ℝ) / Q) hQy_inv
    rw [ZMod.toAddCircle_apply]
    refine (hs.mul_left (ψ k)).congr_fun fun n => ?_
    simp only [Complex.ofReal_exp, Complex.ofReal_mul]
    congr 1; congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have h_all := hasSum_sum (fun k (_ : k ∈ Finset.univ) => hsin_k k)
  have h_feq_sum :
      (∑ k : ZMod Q, ψ k * ((Q : ℂ) * y) *
        (oddKernel (ZMod.toAddCircle k) ((Q : ℝ) ^ 2 * y ^ 2) : ℂ)) =
      (((Q : ℂ) * y) ^ 2)⁻¹ *
        ∑ k : ZMod Q, ψ k * (sinKernel (ZMod.toAddCircle k) (1 / ((Q : ℝ) ^ 2 * y ^ 2)) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [oddKernel_functional_equation, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_cpow hQy.le, h32]
    field_simp [hQ_ne, hy_ne]
  have h_inner : ∀ n : ℤ,
      (∑ k : ZMod Q, ψ k * (-Complex.I * (n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ)) *
        Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ))))) =
        ((Q : ℂ) * y) * (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I) *
          thetaZTerm ψ⁻¹ 1 (1 / ((Q : ℝ) * y)) n := by
    intro n
    have hs : (∑ k : ZMod Q, ψ k * Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ))) =
        gaussSum ψ ((stdAddChar : AddChar (ZMod Q) ℂ).mulShift (n : ZMod Q)) := by
      unfold gaussSum
      simp only [AddChar.mulShift_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [stdAddChar_apply_int_div Q k n]
      congr 2; push_cast; ring
    have hfact : (∑ k : ZMod Q, ψ k * (-Complex.I * (n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ)) *
        Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ))))) =
        (∑ k : ZMod Q, ψ k * Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / Q) * (n : ℝ))) *
          (-Complex.I * (n : ℂ) *
            Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ)))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfact, hs, _root_.gaussSum_mulShift_of_isPrimitive (stdAddChar : AddChar (ZMod Q) ℂ) hψ (n : ZMod Q),
      thetaZTerm_apply]
    have hi : (-Complex.I : ℂ) = (Complex.I : ℂ)⁻¹ := Complex.inv_I.symm
    simp only [pow_one]
    rw [hi]
    have hexp : (((n : ℝ) * (1 / ((Q : ℝ) * y)) : ℝ) : ℂ) ^ 2 =
        (((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp [hQ_ne, hy_ne]
    have hexp2 : Complex.exp (-Real.pi * ((n : ℝ) ^ 2 * (1 / ((Q : ℝ) ^ 2 * y ^ 2) : ℝ))) =
        Complex.exp (-Real.pi * (((n : ℝ) * (1 / ((Q : ℝ) * y)) : ℝ) : ℂ) ^ 2) := by
      rw [hexp]; push_cast; ring
    rw [hexp2]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_intCast]
    field_simp [hQ_ne, hy_ne, Complex.I_ne_zero]
  rw [h_feq_sum, ← h_all.tsum_eq]
  simp_rw [h_inner, tsum_mul_left]
  field_simp [hQ_ne, hy_ne]

private lemma liuTheta_functional_equation_odd {Q : ℕ} [NeZero Q] (hQ : 1 < Q)
    {ψ : DirichletCharacter ℂ Q} (hψ : ψ.IsPrimitive) (hO : ψ.Odd) {y : ℝ} (hy : 0 < y) :
    liuTheta (fun n => ψ n) 1 y =
      DirichletCharacter.rootNumber ψ *
        liuTheta (fun n => ψ⁻¹ n) 1 (1 / ((Q : ℝ) * y)) := by
  have hy_inv : 0 < 1 / ((Q : ℝ) * y) := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    positivity
  have hψiO : ψ⁻¹.Odd := by
    have hneg_inv : ψ⁻¹ (-1 : ZMod Q) = (ψ (-1 : ZMod Q))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg])
    rw [DirichletCharacter.Odd, hneg_inv, hO, inv_neg, inv_one]
  obtain ⟨hsum1, htsum1⟩ := liuTheta_int_tsum_eq_two_mul hQ ψ (Or.inr ⟨hO, rfl⟩) hy
  obtain ⟨_, htsum2⟩ := liuTheta_int_tsum_eq_two_mul hQ ψ⁻¹ (Or.inr ⟨hψiO, rfl⟩) hy_inv
  have h_main := (theta_odd_kernel_decomp ψ hy hsum1).trans (theta_sin_kernel_sum hψ hy)
  set S1 : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else thetaZTerm ψ 1 y (n : ℤ)
  set S2 : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else thetaZTerm ψ⁻¹ 1 (1 / ((Q : ℝ) * y)) (n : ℤ)
  have h_tsum_eq : 2 * S1 =
      ((Q : ℂ) * y)⁻¹ * (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I) * (2 * S2) :=
    htsum1.symm.trans (h_main.trans
      (congrArg ((((Q : ℂ) * y)⁻¹ * (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I)) * ·) htsum2))
  have h_div2 : S1 =
      ((Q : ℂ) * y)⁻¹ * (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I) * S2 := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    calc
      2 * S1 = ((Q : ℂ) * y)⁻¹ * (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I) * (2 * S2) := h_tsum_eq
      _ = 2 * (((Q : ℂ) * y)⁻¹ * (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I) * S2) := by ring
  unfold liuTheta
  simp only [hy, hy_inv, ↓reduceIte]
  have hS1_eq : (∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ n * (((n : ℝ) * y : ℝ) : ℂ) ^ 1 *
      Complex.exp (-Real.pi * (((n : ℝ) * y : ℝ) : ℂ) ^ 2)) = S1 :=
    tsum_congr fun n => by by_cases hn : n = 0 <;> simp [thetaZTerm_apply, hn]
  have hS2_eq : (∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ⁻¹ n * (((n : ℝ) * (1 / ((Q : ℝ) * y)) : ℝ) : ℂ) ^ 1 *
      Complex.exp (-Real.pi * (((n : ℝ) * (1 / ((Q : ℝ) * y)) : ℝ) : ℂ) ^ 2)) = S2 :=
    tsum_congr fun n => by by_cases hn : n = 0 <;> simp [thetaZTerm_apply, hn]
  rw [hS1_eq, hS2_eq, h_div2, DirichletCharacter.rootNumber]
  simp only [hO.not_even, ↓reduceIte, pow_one]
  calc
    (y : ℂ) ^ (1 / 2 : ℂ) *
        (((Q : ℂ) * y)⁻¹ * (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I) * S2)
        = ((y : ℂ) ^ (1 / 2 : ℂ) * ((Q : ℂ) * y)⁻¹) *
            (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I) * S2 := by ring
    _ = (((Q : ℂ) ^ (1 / 2 : ℂ))⁻¹ * (((1 / ((Q : ℝ) * y) : ℝ) : ℂ) ^ (1 / 2 : ℂ))) *
          (gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I) * S2 := by rw [theta_cpow_scale Q hy]
    _ = gaussSum ψ (stdAddChar : AddChar (ZMod Q) ℂ) / Complex.I / (Q : ℂ) ^ (1 / 2 : ℂ) *
          ((((1 / ((Q : ℝ) * y) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * S2) := by ring

theorem liuTheta_functional_equation {Q : ℕ} [NeZero Q] (hQ : 1 < Q)
    {ψ : DirichletCharacter ℂ Q} (hψ : ψ.IsPrimitive) {y : ℝ} (hy : 0 < y) :
    let j := if ψ.Even then 0 else 1
    liuTheta (fun n => ψ n) j y =
      DirichletCharacter.rootNumber ψ *
        liuTheta (fun n => ψ⁻¹ n) j (1 / ((Q : ℝ) * y)) := by
  rcases ψ.even_or_odd with hE | hO
  · simp only [hE, ↓reduceIte]
    exact liuTheta_functional_equation_even hQ hψ hE hy
  · simp only [hO.not_even, ↓reduceIte]
    exact liuTheta_functional_equation_odd hQ hψ hO hy

end RHAssembly.PartVI.Prop46_2
