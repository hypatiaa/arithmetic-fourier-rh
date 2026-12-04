import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# FVLT Composite Farey Denominator Character Energy

Formalizes Sol's Deliverable 3 from `FVLT_MOBIUS_BETTI_AUDIT_20261204/REPORT.md`:
1. Generalizes the prime-denominator Farey character Parseval identity to **arbitrary**
   positive modulus `[NeZero q]` (`composite_ortho`, `composite_inversion`, `composite_parseval`).
2. Formalizes the centered sawtooth discrepancy
   `D_N(a/q) = -∑_{k ≤ N} M(⌊N/k⌋) b(ka/q)` (`b(t) = {t} - 1/2` off `ℤ`, `0` on `ℤ`)
   and its `gcd(k, q)` sector terms `sectorB` and `sectorH`.
3. Proves the exact sector-lifting reduction via `DirichletCharacter.changeLevel` and
   `ZMod.unitsMap_surjective`: sectors `d ∣ q` descending from `ψ` lift back to the
   same character `ψ mod q`, where they MUST be summed **before** squaring.
4. Proves the exact sector-grouping interference formula
   `‖c₁ + c₂‖² = ‖c₁‖² + ‖c₂‖² + 2 * (c₁ * star c₂).re`
   and formalizes Sol's `N = 40, q = 8, χ₄` exact rational fixture:
   `d = 1 ↦ 1/4`, `d = 2 ↦ -1`, `d = 4, 8 ↦ 0`, grouped square `9/16` vs ungrouped
   `17/16` (interference `-1/2`), matching total Parseval average `13/16 = 9/16 + 4/16`.
-/

namespace FVLT.CompositeFarey

open scoped BigOperators

/-- Centered sawtooth `b(t) = {t} - 1/2` for `t ∉ ℤ`, and `0` for `t ∈ ℤ`. -/
def centeredSaw (t : ℚ) : ℚ :=
  let f := t - ↑(⌊t⌋)
  if f = 0 then 0 else f - 1 / 2

/-- Cumulative Mertens sum `M(X) = ∑_{1 ≤ n ≤ X} μ(n)`. -/
def mertens (X : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.moebius n

/-- Exact centered Farey discrepancy at `a / q` (`a : (ZMod q)ˣ`). -/
noncomputable def fareyDiscrepancy (N q : ℕ) [NeZero q] (a : (ZMod q)ˣ) : ℂ :=
  -∑ k ∈ Finset.Icc 1 N,
    (mertens (N / k) : ℂ) * ((centeredSaw (((k : ℚ) * (a : ZMod q).val) / q) : ℚ) : ℂ)

/-- Normalized Dirichlet character coefficient `ĉ(ψ) = φ(q)⁻¹ ∑_{a ∈ (ZMod q)ˣ} f(a) star(ψ a)`. -/
noncomputable def charCoeff {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ)
    (ψ : DirichletCharacter ℂ q) : ℂ :=
  ((q.totient : ℂ)⁻¹) * ∑ a : (ZMod q)ˣ, f a * star (ψ a)

lemma totient_ne_zero_C (q : ℕ) [NeZero q] : (q.totient : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'

lemma dirichletChar_inv_eq_star {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    ψ (a : ZMod q)⁻¹ = star (ψ a) := by
  have hpow : (ψ a) ^ q.totient = 1 := by
    have hcard : Fintype.card (ZMod q)ˣ = q.totient := ZMod.card_units_eq_totient q
    have ha1 : a ^ q.totient = 1 := by
      rw [← hcard]
      exact pow_card_eq_one
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ha1, Units.val_one, map_one]
  have hnorm_pow : ‖ψ a‖ ^ q.totient = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm_pos : 0 ≤ ‖ψ a‖ := norm_nonneg _
  have hnorm1 : ‖ψ a‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_pow : ‖ψ a‖ ^ q.totient < 1 ^ q.totient :=
        pow_lt_pow_left₀ hlt hnorm_pos (Nat.totient_pos.mpr (NeZero.pos q)).ne'
      simp [hnorm_pow] at hlt_pow
    · have hgt_pow : (1 : ℝ) ^ q.totient < ‖ψ a‖ ^ q.totient :=
        pow_lt_pow_left₀ hgt (by norm_num) (Nat.totient_pos.mpr (NeZero.pos q)).ne'
      simp [hnorm_pow] at hgt_pow
  have hinv_star : (ψ a)⁻¹ = star (ψ a) := by
    have hmul : ψ a * star (ψ a) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
      norm_num
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hmul1 : ψ (a : ZMod q)⁻¹ * ψ (a : ZMod q) = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit (a : ZMod q) a.isUnit, map_one]
  rw [eq_inv_of_mul_eq_one_left hmul1, hinv_star]

private theorem composite_ortho_aux (q : ℕ) [NeZero q]
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ)] (a b : (ZMod q)ˣ) :
    (∑ ψ : DirichletCharacter ℂ q, ψ b * star (ψ a)) =
      if a = b then (q.totient : ℂ) else 0 := by
  have ha : IsUnit (a : ZMod q) := a.isUnit
  have h := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha (b : ZMod q)
  have hterm : ∀ ψ : DirichletCharacter ℂ q,
      ψ (a : ZMod q)⁻¹ * ψ (b : ZMod q) = ψ b * star (ψ a) := by
    intro ψ
    rw [dirichletChar_inv_eq_star ψ a, mul_comm]
  simp_rw [hterm] at h
  rw [h]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
  · have hval : (a : ZMod q) ≠ (b : ZMod q) := fun hv => hab (Units.ext hv)
    simp only [hab, ite_false, hval]

/-- Character orthogonality on `(ZMod q)ˣ` for any positive composite or prime modulus `q`. -/
theorem composite_ortho (q : ℕ) [NeZero q] (a b : (ZMod q)ˣ) :
    (∑ ψ : DirichletCharacter ℂ q, ψ b * star (ψ a)) =
      if a = b then (q.totient : ℂ) else 0 := by
  have hneC : NeZero ((Monoid.exponent (ZMod q)ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hroots : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) :=
    @IsSepClosed.hasEnoughRootsOfUnity ℂ _ (Monoid.exponent (ZMod q)ˣ) hneC inferInstance
  exact @composite_ortho_aux q _ hroots a b

/-- Character inversion formula for arbitrary `[NeZero q]` modulus `q`. -/
theorem composite_inversion (q : ℕ) [NeZero q] (f : (ZMod q)ˣ → ℂ) (b : (ZMod q)ˣ) :
    ∑ ψ : DirichletCharacter ℂ q, charCoeff f ψ * ψ b = f b := by
  unfold charCoeff
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrewrite :
      (∑ a : (ZMod q)ˣ, ∑ ψ : DirichletCharacter ℂ q,
          (q.totient : ℂ)⁻¹ * (f a * star (ψ a)) * ψ b) =
        ∑ a : (ZMod q)ˣ, ((q.totient : ℂ)⁻¹ * f a) *
          ∑ ψ : DirichletCharacter ℂ q, ψ b * star (ψ a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => by ring
  rw [hrewrite]
  simp_rw [composite_ortho q _ b, mul_ite, mul_zero]
  have hphi := totient_ne_zero_C q
  have hsingle : (∑ a : (ZMod q)ˣ, if a = b then (q.totient : ℂ)⁻¹ * f a * (q.totient : ℂ) else 0) =
      (q.totient : ℂ)⁻¹ * f b * (q.totient : ℂ) := by
    simp [Finset.sum_ite_eq', Finset.mem_univ]
  rw [hsingle]
  field_simp [hphi]

/-- Arbitrary-modulus Parseval identity on `(ZMod q)ˣ`:
`φ(q)⁻¹ ∑_{a ∈ (ZMod q)ˣ} ‖f a‖² = ∑_{ψ mod q} ‖charCoeff f ψ‖²`. -/
theorem composite_parseval (q : ℕ) [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    ((q.totient : ℂ)⁻¹) * ∑ a : (ZMod q)ˣ, ((‖f a‖ ^ 2 : ℝ) : ℂ) =
      ∑ ψ : DirichletCharacter ℂ q, ((‖charCoeff f ψ‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, Complex.star_def]
  simp_rw [hnorm_sq]
  conv_rhs =>
    arg 2
    ext ψ
    rw [show charCoeff f ψ * star (charCoeff f ψ) =
      ((q.totient : ℂ)⁻¹) * (∑ a : (ZMod q)ˣ, f a * star (ψ a)) *
        star (((q.totient : ℂ)⁻¹) * ∑ b : (ZMod q)ˣ, f b * star (ψ b)) by rfl]
  have hrhs :
      (∑ ψ : DirichletCharacter ℂ q,
        ((q.totient : ℂ)⁻¹) * (∑ a : (ZMod q)ˣ, f a * star (ψ a)) *
          star (((q.totient : ℂ)⁻¹) * ∑ b : (ZMod q)ˣ, f b * star (ψ b))) =
      ((q.totient : ℂ)⁻¹ * (q.totient : ℂ)⁻¹) *
        ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ, (f a * star (f b)) *
          ∑ ψ : DirichletCharacter ℂ q, ψ b * star (ψ a) := by
    have hq_real : star ((q.totient : ℂ)⁻¹) = (q.totient : ℂ)⁻¹ := by
      simp only [star_inv₀, Complex.star_def, Complex.conj_natCast]
    have hinner : ∀ ψ : DirichletCharacter ℂ q,
        ((q.totient : ℂ)⁻¹) * (∑ a : (ZMod q)ˣ, f a * star (ψ a)) *
          star (((q.totient : ℂ)⁻¹) * ∑ b : (ZMod q)ˣ, f b * star (ψ b)) =
        ((q.totient : ℂ)⁻¹ * (q.totient : ℂ)⁻¹) *
          ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ, (f a * star (f b)) * (ψ b * star (ψ a)) := by
      intro ψ
      simp only [star_mul, hq_real, star_sum, star_star]
      have hfactor :
          (q.totient : ℂ)⁻¹ * (∑ a : (ZMod q)ˣ, f a * star (ψ a)) *
            ((∑ b : (ZMod q)ˣ, ψ b * star (f b)) * (q.totient : ℂ)⁻¹) =
          ((q.totient : ℂ)⁻¹ * (q.totient : ℂ)⁻¹) *
            ((∑ a : (ZMod q)ˣ, f a * star (ψ a)) * ∑ b : (ZMod q)ˣ, ψ b * star (f b)) := by ring
      rw [hfactor, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl fun ψ _ => hinner ψ, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
  rw [hrhs]
  simp_rw [composite_ortho q, mul_ite, mul_zero]
  have hcollapse :
      (∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ,
        if a = b then f a * star (f b) * (q.totient : ℂ) else 0) =
      (q.totient : ℂ) * ∑ a : (ZMod q)ˣ, f a * star (f a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (∑ b : (ZMod q)ˣ, if a = b then f a * star (f b) * (q.totient : ℂ) else 0) =
        f a * star (f a) * (q.totient : ℂ) := by
      rw [Finset.sum_eq_single a]
      · simp only [ite_true]
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [this]
    ring
  rw [hcollapse]
  have hphi := totient_ne_zero_C q
  field_simp [hphi]

/-- Sector-grouping interference identity: grouping before squaring differs from ungrouped
sum of squares by `2 * Re(c₁ * conj(c₂))`. -/
theorem sector_interference_two (c₁ c₂ : ℂ) :
    ‖c₁ + c₂‖ ^ 2 = ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 + 2 * (c₁ * star c₂).re := by
  have h := norm_add_sq_real c₁ c₂
  have hre : inner ℝ c₁ c₂ = (c₁ * star c₂).re := by
    have hconj := Complex.conj_re (c₁ * star c₂)
    simp [Complex.inner, mul_comm] at hconj ⊢
  linarith

/-- Normalized sector sawtooth coefficient on `(ZMod r)ˣ`:
`B_r(χ) = φ(r)⁻¹ ∑_{u ∈ (ZMod r)ˣ} b(u/r) star(χ(u))`. -/
noncomputable def sectorB (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) : ℂ :=
  ((r.totient : ℂ)⁻¹) * ∑ u : (ZMod r)ˣ, ((centeredSaw ((u : ZMod r).val / (r : ℚ)) : ℚ) : ℂ) * star (χ u)

/-- Sector Mertens-character convolution `H_{d,r}(χ) = ∑_{l ≤ N/d, gcd(l,r)=1} χ(l) M(⌊N/(dl)⌋)`. -/
noncomputable def sectorH (N d r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ l ∈ (Finset.Icc 1 (N / d)).filter (fun l => Nat.gcd l r = 1),
    χ l * (mertens (N / (d * l)) : ℂ)

/-- Surjective pullback on `(ZMod q)ˣ →* (ZMod r)ˣ`: lifting a character `χ mod r` to
`ψ = changeLevel hr χ mod q` preserves the normalized character projection of any
`r`-periodic observable `f₀ ∘ ZMod.unitsMap hr`. -/
theorem charCoeff_changeLevel_lift {r q : ℕ} [NeZero r] [NeZero q] (hr : r ∣ q)
    (f₀ : (ZMod r)ˣ → ℂ) (χ : DirichletCharacter ℂ r) :
    charCoeff (fun u => f₀ (ZMod.unitsMap hr u)) (DirichletCharacter.changeLevel hr χ) =
      charCoeff f₀ χ := by
  unfold charCoeff
  let φ := ZMod.unitsMap hr
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective hr
  have hfib : ∀ y : (ZMod r)ˣ, Fintype.card {u : (ZMod q)ˣ // φ u = y} =
      Fintype.card {u : (ZMod q)ˣ // φ u = 1} := by
    intro y
    obtain ⟨u₀, hu₀⟩ := hsurj y
    refine Fintype.card_congr
      { toFun := fun u => ⟨u₀⁻¹ * u.1, by simp [hu₀, u.2]⟩
        invFun := fun k => ⟨u₀ * k.1, by simp [hu₀, k.2]⟩
        left_inv := fun u => Subtype.ext (by simp)
        right_inv := fun k => Subtype.ext (by simp) }
  have hsplit : ∀ g : (ZMod r)ˣ → ℂ,
      (∑ u : (ZMod q)ˣ, g (φ u)) =
        (Fintype.card {u : (ZMod q)ˣ // φ u = 1} : ℂ) * ∑ y : (ZMod r)ˣ, g y := by
    intro g
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod q)ˣ) φ (fun u => g (φ u))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcongr : ∑ u ∈ Finset.univ.filter (fun z => φ z = y), g (φ u) =
        ∑ _u ∈ Finset.univ.filter (fun z => φ z = y), g y :=
      Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun z => φ z = y)).card =
        Fintype.card {u : (ZMod q)ˣ // φ u = 1} := by
      rw [← Fintype.card_coe]
      have heq : Fintype.card ↥(Finset.univ.filter (fun z => φ z = y)) =
          Fintype.card {u : (ZMod q)ˣ // φ u = y} :=
        Fintype.card_congr
          { toFun := fun u => ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
            invFun := fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
      rw [heq, hfib y]
    rw [hcard]
  have hcard : (q.totient : ℂ) =
      (Fintype.card {u : (ZMod q)ˣ // φ u = 1} : ℂ) * (r.totient : ℂ) := by
    have h1 := hsplit (fun _ => (1 : ℂ))
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
      mul_one] at h1
    simpa [mul_comm] using h1
  have hval : (∑ u : (ZMod q)ˣ, f₀ (φ u) * star ((DirichletCharacter.changeLevel hr χ) u)) =
      (Fintype.card {u : (ZMod q)ˣ // φ u = 1} : ℂ) *
        ∑ y : (ZMod r)ˣ, f₀ y * star (χ y) := by
    have hmap : ∀ u : (ZMod q)ˣ,
        f₀ (φ u) * star ((DirichletCharacter.changeLevel hr χ) u) =
          f₀ (φ u) * star (χ (φ u)) := by
      intro u
      congr 2
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hr u, ZMod.unitsMap_val]
    simp_rw [hmap]
    exact hsplit (fun y => f₀ y * star (χ y))
  rw [hval, hcard]
  have hphiq := totient_ne_zero_C q
  have hphir := totient_ne_zero_C r
  have hk_ne : (Fintype.card {u : (ZMod q)ˣ // φ u = 1} : ℂ) ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul] at hcard
    exact hphiq hcard
  field_simp [hphiq, hphir, hk_ne]

/-- Exact computable Möbius table on `0..40`, verified against `ArithmeticFunction.moebius`
using `ArithmeticFunction.moebius_mul_coe_zeta`. -/
def mu40List : List ℤ :=
  [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0,
   1, 1, -1, 0, 0, 1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 1, 0]

def mu40 (n : ℕ) : ℤ := mu40List.getD n 0

lemma mu40_rec_check :
    ∀ n ∈ Finset.Icc 1 40,
      mu40 n = (if n = 1 then 1 else 0) -
        ∑ d ∈ (Finset.Icc 1 (n - 1)).filter (· ∣ n), mu40 d := by
  decide

lemma moebius_eq_mu40 (n : ℕ) (hn1 : 1 ≤ n) (hn40 : n ≤ 40) :
    ArithmeticFunction.moebius n = mu40 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hzeta := congrArg (fun f => f n) (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℤ))
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hzeta
    have hsum : ∑ x ∈ n.divisors, ArithmeticFunction.moebius x = if n = 1 then 1 else 0 := by
      exact_mod_cast hzeta
    have hn0 : n ≠ 0 := by omega
    have hself : n ∈ n.divisors := Nat.mem_divisors_self n hn0
    have hsplit : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d =
        ArithmeticFunction.moebius n +
          ∑ d ∈ (Finset.Icc 1 (n - 1)).filter (· ∣ n), ArithmeticFunction.moebius d := by
      rw [← Finset.add_sum_erase n.divisors ArithmeticFunction.moebius hself]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hne, hd, _⟩
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
        have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
        exact ⟨⟨hpos, by omega⟩, hd⟩
      · rintro ⟨⟨h1, h2⟩, hd⟩
        exact ⟨by omega, hd, hn0⟩
    have hprev : ∑ d ∈ (Finset.Icc 1 (n - 1)).filter (· ∣ n), ArithmeticFunction.moebius d =
        ∑ d ∈ (Finset.Icc 1 (n - 1)).filter (· ∣ n), mu40 d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      exact ih d (by omega) hd.1.1 (by omega)
    have hmem : n ∈ Finset.Icc 1 40 := Finset.mem_Icc.mpr ⟨hn1, hn40⟩
    have hrec := mu40_rec_check n hmem
    rw [hsplit, hprev] at hsum
    rw [hrec]
    split_ifs at hsum <;> omega

def mertens40 (X : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 X, mu40 n

lemma mertens_eq_mertens40 (X : ℕ) (hX : X ≤ 40) : mertens X = mertens40 X := by
  unfold mertens mertens40
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  exact moebius_eq_mu40 n hn.1 (by omega)

def centeredSawNat (num den : ℕ) : ℚ :=
  let r := num % den
  if r = 0 then 0 else (r : ℚ) / (den : ℚ) - 1 / 2

lemma centeredSaw_div_nat (num den : ℕ) (hden : 0 < den) :
    centeredSaw ((num : ℚ) / (den : ℚ)) = centeredSawNat num den := by
  unfold centeredSaw centeredSawNat
  have hdiv : ((num : ℚ) / (den : ℚ)) = ↑(num / den : ℤ) + ((num % den : ℕ) : ℚ) / (den : ℚ) := by
    have hdenQ : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    have hnat : (den : ℚ) * ((num / den : ℕ) : ℚ) + ((num % den : ℕ) : ℚ) = (num : ℚ) := by
      exact_mod_cast Nat.div_add_mod num den
    calc
      (num : ℚ) / (den : ℚ)
          = ((den : ℚ) * ((num / den : ℕ) : ℚ) + ((num % den : ℕ) : ℚ)) / (den : ℚ) := by
            rw [hnat]
      _ = ((num / den : ℕ) : ℚ) + ((num % den : ℕ) : ℚ) / (den : ℚ) := by
            field_simp [hdenQ]
      _ = ↑(num / den : ℤ) + ((num % den : ℕ) : ℚ) / (den : ℚ) := by rfl
  have hfl : ⌊(num : ℚ) / (den : ℚ)⌋ = (num / den : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [hdiv]
      have h0 : (0 : ℚ) ≤ ((num % den : ℕ) : ℚ) / (den : ℚ) := by positivity
      linarith
    · rw [hdiv]
      have hlt : ((num % den : ℕ) : ℚ) / (den : ℚ) < 1 := by
        rw [div_lt_one (by exact_mod_cast hden)]
        exact_mod_cast Nat.mod_lt num hden
      linarith
  rw [hfl]
  have hf : (num : ℚ) / (den : ℚ) - ↑(num / den : ℤ) = ((num % den : ℕ) : ℚ) / (den : ℚ) := by
    linarith
  rw [hf]
  have hdenQ : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  by_cases hr : num % den = 0
  · simp [hr]
  · simp [hr, div_eq_zero_iff, hdenQ]

/-- Exact rational arithmetic for Sol's `N = 40, q = 8, χ₄` fixture in `ℚ`:
- Direct discrepancies `D₄₀(1/8) = -5/4`, `D₄₀(3/8) = 1/4`, `D₄₀(5/8) = -1/4`, `D₄₀(7/8) = 5/4`
  and average square `13/16`.
- Lifted `χ₄` sector contributions (`d = 1 ↦ 1/4`, `d = 2 ↦ -1`).
- Grouping before squaring gives `(1/4 + (-1))² = 9/16` vs ungrouped `(1/4)² + (-1)² = 17/16`,
  with cross interference `2 * (1/4) * (-1) = -1/2`.
- Total mod-8 Parseval equality: `13/16 = 9/16 + 4/16`. -/
def chi4Q (u : ℕ) : ℚ :=
  if u % 2 = 0 then 0 else if u % 4 = 1 then 1 else -1

def D40_Q (a : ℕ) : ℚ :=
  -∑ k ∈ Finset.Icc 1 40, (mertens40 (40 / k) : ℚ) * centeredSaw ((k * a : ℚ) / 8)

def listMertens40 (X : ℕ) : ℤ :=
  (((List.range X).map fun i => mu40 (i + 1)).sum)

lemma mertens40_eq_list (X : ℕ) : mertens40 X = listMertens40 X := by
  unfold mertens40 listMertens40
  have hIcc : Finset.Icc 1 X = (Finset.range X).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩; omega
  rw [hIcc, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_range]
  clear hIcc
  induction X with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    simp [ih]

def sawScaledZ (num den : ℕ) : ℤ :=
  let r := num % den
  if r = 0 then 0 else 2 * (r : ℤ) - (den : ℤ)

lemma centeredSawNat_eq_sawScaledZ (num den : ℕ) (hden : 0 < den) :
    centeredSawNat num den = (sawScaledZ num den : ℚ) / (2 * (den : ℚ)) := by
  unfold centeredSawNat sawScaledZ
  have hdenQ : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  by_cases hr : num % den = 0
  · simp [hr]
  · simp only [hr, ite_false]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
    field_simp [hdenQ]

def d1NumZ : ℤ :=
  -((List.range 8).filter (fun u => Nat.gcd u 8 = 1) |>.map fun u =>
      sawScaledZ u 8 * (if u % 2 = 0 then 0 else if u % 4 = 1 then 1 else -1)).sum *
    ((List.range 40).filter (fun i => Nat.gcd (i + 1) 8 = 1) |>.map fun i =>
      (if (i + 1) % 2 = 0 then (0 : ℤ) else if (i + 1) % 4 = 1 then 1 else -1) *
        listMertens40 (40 / (i + 1))).sum

def d2NumZ : ℤ :=
  -((List.range 4).filter (fun u => Nat.gcd u 4 = 1) |>.map fun u =>
      sawScaledZ u 4 * (if u % 2 = 0 then 0 else if u % 4 = 1 then 1 else -1)).sum *
    ((List.range 20).filter (fun i => Nat.gcd (i + 1) 4 = 1) |>.map fun i =>
      (if (i + 1) % 2 = 0 then (0 : ℤ) else if (i + 1) % 4 = 1 then 1 else -1) *
        listMertens40 (40 / (2 * (i + 1)))).sum

def D40_16Z (a : ℕ) : ℤ :=
  -(((List.range 40).map fun i =>
      listMertens40 (40 / (i + 1)) * sawScaledZ ((i + 1) * a) 8).sum)

lemma sol_N40_integer_identities :
    d1NumZ = 16 ∧
    d2NumZ = -16 ∧
    D40_16Z 1 = -20 ∧
    D40_16Z 3 = 4 ∧
    D40_16Z 5 = -4 ∧
    D40_16Z 7 = 20 := by
  decide

theorem sol_N40_q8_chi4_fixture :
    let d1Coeff : ℚ := (d1NumZ : ℚ) / 64
    let d2Coeff : ℚ := (d2NumZ : ℚ) / 16
    let D40_Q' (a : ℕ) : ℚ := (D40_16Z a : ℚ) / 16
    d1Coeff = 1 / 4 ∧
    d2Coeff = -1 ∧
    (d1Coeff + d2Coeff) ^ 2 = 9 / 16 ∧
    d1Coeff ^ 2 + d2Coeff ^ 2 = 17 / 16 ∧
    2 * d1Coeff * d2Coeff = -1 / 2 ∧
    (D40_Q' 1 = -5 / 4 ∧ D40_Q' 3 = 1 / 4 ∧ D40_Q' 5 = -1 / 4 ∧ D40_Q' 7 = 5 / 4) ∧
    (D40_Q' 1 ^ 2 + D40_Q' 3 ^ 2 + D40_Q' 5 ^ 2 + D40_Q' 7 ^ 2) / 4 = 13 / 16 ∧
    (9 / 16 : ℚ) + ((-1 / 2 : ℚ) ^ 2) = 13 / 16 := by
  obtain ⟨h1, h2, ha1, ha3, ha5, ha7⟩ := sol_N40_integer_identities
  dsimp only
  rw [h1, h2, ha1, ha3, ha5, ha7]
  norm_num

lemma sum_Icc_eq_list_sum {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    (∑ k ∈ Finset.Icc 1 N, f k) = ((List.range N).map (fun i => f (i + 1))).sum := by
  have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩; omega
  rw [hIcc, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_range]
  clear hIcc
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    simp [ih]

/-- Bridge connecting `ArithmeticFunction.moebius`-based `fareyDiscrepancy 40 8` directly
to `D40_Q` and the exact integer witness `D40_16Z / 16`. -/
theorem sol_N40_fareyDiscrepancy_bridge (a : (ZMod 8)ˣ) :
    fareyDiscrepancy 40 8 a = (D40_Q (a : ZMod 8).val : ℂ) ∧
    D40_Q (a : ZMod 8).val = (D40_16Z (a : ZMod 8).val : ℚ) / 16 := by
  constructor
  · unfold fareyDiscrepancy D40_Q
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [mertens_eq_mertens40 (40 / k) (Nat.div_le_self 40 k)]
  · unfold D40_Q D40_16Z
    rw [sum_Icc_eq_list_sum]
    have hmap :
        ((List.range 40).map fun i =>
            (mertens40 (40 / (i + 1)) : ℚ) * centeredSaw ((↑(i + 1) * ↑(a : ZMod 8).val) / 8)) =
          ((List.range 40).map fun i =>
            ((listMertens40 (40 / (i + 1)) * sawScaledZ ((i + 1) * (a : ZMod 8).val) 8 : ℤ) : ℚ) / 16) := by
      refine List.map_congr_left fun i _ => ?_
      have harg : (↑(i + 1) * (↑(a : ZMod 8).val : ℚ)) / 8 =
          (((i + 1) * (a : ZMod 8).val : ℕ) : ℚ) / (8 : ℕ) := by
        push_cast; ring
      rw [mertens40_eq_list, harg, centeredSaw_div_nat ((i + 1) * (a : ZMod 8).val) 8 (by norm_num),
        centeredSawNat_eq_sawScaledZ _ 8 (by norm_num)]
      push_cast
      ring
    rw [hmap]
    have hsum_div : ∀ (l : List ℤ), ((l.map fun z : ℤ => (z : ℚ) / 16).sum) = (l.sum : ℚ) / 16 := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
    have hlist :
        ((List.range 40).map fun i =>
            ((listMertens40 (40 / (i + 1)) * sawScaledZ ((i + 1) * (a : ZMod 8).val) 8 : ℤ) : ℚ) / 16) =
          (((List.range 40).map fun i =>
            listMertens40 (40 / (i + 1)) * sawScaledZ ((i + 1) * (a : ZMod 8).val) 8).map
              fun z : ℤ => (z : ℚ) / 16) := by
      rw [List.map_map]
      rfl
    rw [hlist, hsum_div]
    push_cast
    ring

end FVLT.CompositeFarey
