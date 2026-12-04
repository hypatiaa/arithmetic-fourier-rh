import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Fibre Bijection and Riesz Weight Reduction

Formalizes the finite cyclotomic-fibre weight identity from Baiying Liu,
*On a complete written proof of the Riemann Hypothesis* (`arXiv:2611.38136v1`,
27 Nov 2026; following Sernau [65] and Alpöge [3]), Section 2.1, Section 2.3,
and Section 5 (p. 29), together with arithmetic checks on Liu's base modulus
`q0 = 18480` and residue `d0 = 9239`.

Attribution:
- Mathematical source: Baiying Liu (`arXiv:2611.38136v1`, §§2.1, 2.3, 5).
- Formalization workspace preparation for `saphir` (Vision seat).
-/

open scoped BigOperators

namespace BaiyingLiu.CyclotomicFibre

/-- If every prime factor of `q1` divides `q0` and `n ≡ 1 (mod q0)`, then `n`
is coprime to `q1`. Used in Liu Section 5 (`p. 29`) since `q0` and `q1` share
the same prime divisors. -/
theorem coprime_of_mod_eq_one {q0 q1 n : ℕ}
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ q1 → p ∣ q0) (hn : n % q0 = 1) :
    Nat.Coprime n q1 := by
  refine Nat.coprime_of_dvd fun p hp hpn hpk => ?_
  have hp0 : p ∣ q0 := hprimes p hp hpk
  have h1 : p ∣ n % q0 := (Nat.dvd_mod_iff hp0).mpr hpn
  rw [hn] at h1
  exact hp.not_dvd_one h1

/-- Fibre `Φ_a = {τ ∈ (ZMod q1)ˣ : τ ≡ 1 (mod q0)}` (Liu Section 2.3, p. 14). -/
def phiA (q0 q1 : ℕ) [NeZero q1] : Finset (ZMod q1)ˣ :=
  Finset.univ.filter (fun τ => (τ : ZMod q1).val % q0 = 1)

/-- Fibre of `-1 (mod q0)` inside `(ZMod q1)ˣ`, containing the subset `T`
(Liu Section 2.3 & Section 5, p. 29). -/
def negFibre (q0 q1 : ℕ) [NeZero q1] : Finset (ZMod q1)ˣ :=
  Finset.univ.filter (fun τ => (τ : ZMod q1).val % q0 = q0 - 1)

/-- Action of `⟨-n⟩` on `(ZMod q1)ˣ`: multiplication by the unit `-n` when
`Nat.Coprime n q1`, and the identity otherwise (Liu Section 2.3, p. 14 & p. 29). -/
noncomputable def fibreAct (q1 n : ℕ) [NeZero q1] (τ : (ZMod q1)ˣ) : (ZMod q1)ˣ :=
  if h : Nat.Coprime n q1 then -(ZMod.unitOfCoprime n h) * τ else τ

private theorem fibreAct_pos {q1 n : ℕ} [NeZero q1] (h : Nat.Coprime n q1)
    (τ : (ZMod q1)ˣ) : fibreAct q1 n τ = -(ZMod.unitOfCoprime n h) * τ := by
  unfold fibreAct
  split_ifs
  rfl

private theorem fibreAct_neg {q1 n : ℕ} [NeZero q1] (h : ¬ Nat.Coprime n q1)
    (τ : (ZMod q1)ˣ) : fibreAct q1 n τ = τ := by
  unfold fibreAct
  split_ifs
  rfl

private theorem zmod_castHom_val_eq_mod {q0 q1 : ℕ} [NeZero q0] [NeZero q1]
    (hdiv : q0 ∣ q1) (z : ZMod q1) :
    (ZMod.castHom hdiv (ZMod q0) z : ZMod q0) = ((z.val % q0 : ℕ) : ZMod q0) := by
  have hz : ZMod.castHom hdiv (ZMod q0) z = (z.val : ZMod q0) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    simp
  rw [hz, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq z.val q0).symm

private theorem cast_eq_one_iff_mod {q0 q1 : ℕ} [NeZero q1]
    (hq0 : 1 < q0) (hdiv : q0 ∣ q1) (z : ZMod q1) :
    ZMod.castHom hdiv (ZMod q0) z = 1 ↔ z.val % q0 = 1 := by
  have : NeZero q0 := ⟨by omega⟩
  rw [zmod_castHom_val_eq_mod hdiv z]
  constructor
  · intro h
    have hm : (z.val % q0 : ℕ) % q0 = 1 % q0 :=
      (ZMod.natCast_eq_natCast_iff (z.val % q0) 1 q0).mp (by simpa using h)
    rwa [Nat.mod_mod, Nat.mod_eq_of_lt hq0] at hm
  · intro h
    rw [h]
    simp

private theorem cast_eq_neg_one_iff_mod {q0 q1 : ℕ} [NeZero q1]
    (hq0 : 1 < q0) (hdiv : q0 ∣ q1) (z : ZMod q1) :
    ZMod.castHom hdiv (ZMod q0) z = -1 ↔ z.val % q0 = q0 - 1 := by
  have : NeZero q0 := ⟨by omega⟩
  rw [zmod_castHom_val_eq_mod hdiv z]
  have hneg1 : (-1 : ZMod q0) = ((q0 - 1 : ℕ) : ZMod q0) := by
    rw [Nat.cast_sub (le_of_lt hq0), Nat.cast_one, ZMod.natCast_self, zero_sub]
  rw [hneg1]
  constructor
  · intro h
    have hm : (z.val % q0 : ℕ) % q0 = (q0 - 1) % q0 :=
      (ZMod.natCast_eq_natCast_iff (z.val % q0) (q0 - 1) q0).mp h
    rwa [Nat.mod_mod, Nat.mod_eq_of_lt (by omega : q0 - 1 < q0)] at hm
  · intro h
    rw [h]

private theorem neg_one_ne_one_zmod {q0 : ℕ} (hq0 : 3 ≤ q0) : (-1 : ZMod q0) ≠ 1 := by
  have : NeZero q0 := ⟨by omega⟩
  intro h
  have h2 : ((2 : ℕ) : ZMod q0) = 0 := by
    have h1 := congrArg (fun x : ZMod q0 => x + 1) h
    norm_num at h1
    norm_num
    exact h1.symm
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hle := Nat.le_of_dvd (by norm_num) h2
  omega

/-- Bijection count on the cyclotomic fibres (Liu Section 5, p. 29):
`#{τ ∈ Φ_a : ⟨-n⟩τ ∈ T} = |T|` if `n ≡ 1 (mod q0)` and `0` otherwise. -/
theorem fibre_hit_count {q0 q1 : ℕ} [NeZero q1] (hq0 : 3 ≤ q0)
    (hdiv : q0 ∣ q1) (hprimes : ∀ p : ℕ, p.Prime → p ∣ q1 → p ∣ q0)
    {T : Finset (ZMod q1)ˣ} (hT : T ⊆ negFibre q0 q1) (n : ℕ) :
    ((phiA q0 q1).filter (fun τ => fibreAct q1 n τ ∈ T)).card =
      if n % q0 = 1 then T.card else 0 := by
  have : NeZero q0 := ⟨by omega⟩
  have hq01 : 1 < q0 := by omega
  by_cases hn : n % q0 = 1
  · simp only [hn, ↓reduceIte]
    have hcop : Nat.Coprime n q1 := coprime_of_mod_eq_one hprimes hn
    let u : (ZMod q1)ˣ := -(ZMod.unitOfCoprime n hcop)
    have hcast_u : ZMod.castHom hdiv (ZMod q0) (u : ZMod q1) = -1 := by
      have hnc : ZMod.castHom hdiv (ZMod q0) (n : ZMod q1) = 1 := by
        rw [map_natCast, ← Nat.mod_add_div n q0, hn]
        push_cast
        simp
      have hu : (u : ZMod q1) = -(n : ZMod q1) := by
        simp [u, ZMod.coe_unitOfCoprime]
      rw [hu, map_neg, hnc]
    have hcast_uinv : ZMod.castHom hdiv (ZMod q0) ((u⁻¹ : (ZMod q1)ˣ) : ZMod q1) = -1 := by
      have hm : ZMod.castHom hdiv (ZMod q0) ((u⁻¹ : (ZMod q1)ˣ) : ZMod q1) * (-1) = 1 := by
        calc
          ZMod.castHom hdiv (ZMod q0) ((u⁻¹ : (ZMod q1)ˣ) : ZMod q1) * (-1)
              = ZMod.castHom hdiv (ZMod q0) ((u⁻¹ : (ZMod q1)ˣ) : ZMod q1) *
                  ZMod.castHom hdiv (ZMod q0) (u : ZMod q1) := by rw [hcast_u]
          _ = ZMod.castHom hdiv (ZMod q0) (((u⁻¹ * u : (ZMod q1)ˣ) : ZMod q1)) := by
              rw [Units.val_mul, map_mul]
          _ = ZMod.castHom hdiv (ZMod q0) (1 : ZMod q1) := by simp
          _ = 1 := map_one _
      have hm2 := congrArg (fun z : ZMod q0 => z * (-1)) hm
      simpa [mul_assoc] using hm2
    refine Finset.card_bij (fun τ _ => fibreAct q1 n τ)
      (fun _ h => (Finset.mem_filter.mp h).2) ?_ ?_
    · intro τ₁ _ τ₂ _ heq
      rw [fibreAct_pos hcop, fibreAct_pos hcop] at heq
      exact mul_left_cancel heq
    · intro σ hσ
      refine ⟨u⁻¹ * σ, ?_, ?_⟩
      · have hσ_mem : σ ∈ negFibre q0 q1 := hT hσ
        simp only [negFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hσ_mem
        have hσ_cast : ZMod.castHom hdiv (ZMod q0) (σ : ZMod q1) = -1 :=
          (cast_eq_neg_one_iff_mod hq01 hdiv _).mpr hσ_mem
        have hprod_cast : ZMod.castHom hdiv (ZMod q0) (((u⁻¹ * σ : (ZMod q1)ˣ) : ZMod q1)) = 1 := by
          rw [Units.val_mul, map_mul, hcast_uinv, hσ_cast, neg_mul_neg, one_mul]
        have hmem_phi : u⁻¹ * σ ∈ phiA q0 q1 := by
          simp only [phiA, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (cast_eq_one_iff_mod hq01 hdiv _).mp hprod_cast
        have hact_eq : fibreAct q1 n (u⁻¹ * σ) = σ := by
          rw [fibreAct_pos hcop]
          change u * (u⁻¹ * σ) = σ
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        exact Finset.mem_filter.mpr ⟨hmem_phi, by rw [hact_eq]; exact hσ⟩
      · rw [fibreAct_pos hcop]
        change u * (u⁻¹ * σ) = σ
        rw [← mul_assoc, mul_inv_cancel, one_mul]
  · simp only [hn, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ hτ hit
    simp only [phiA, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have hτ_cast : ZMod.castHom hdiv (ZMod q0) (τ : ZMod q1) = 1 :=
      (cast_eq_one_iff_mod hq01 hdiv _).mpr hτ
    have hhit_mem := hT hit
    simp only [negFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hhit_mem
    have hact_cast : ZMod.castHom hdiv (ZMod q0) ((fibreAct q1 n τ : (ZMod q1)ˣ) : ZMod q1) = -1 :=
      (cast_eq_neg_one_iff_mod hq01 hdiv _).mpr hhit_mem
    by_cases hcop : Nat.Coprime n q1
    · have hact_eq : (fibreAct q1 n τ : ZMod q1) = -(n : ZMod q1) * (τ : ZMod q1) := by
        rw [fibreAct_pos hcop, Units.val_mul, Units.val_neg, ZMod.coe_unitOfCoprime]
      rw [hact_eq, map_mul, map_neg, map_natCast, hτ_cast, mul_one] at hact_cast
      have hnq0 : (n : ZMod q0) = 1 := neg_inj.mp hact_cast
      have hmod : n % q0 = 1 := by
        have hm : n % q0 = 1 % q0 :=
          (ZMod.natCast_eq_natCast_iff n 1 q0).mp (by simpa using hnq0)
        rwa [Nat.mod_eq_of_lt hq01] at hm
      exact hn hmod
    · have hact_eq : fibreAct q1 n τ = τ := fibreAct_neg hcop τ
      rw [hact_eq, hτ_cast] at hact_cast
      exact neg_one_ne_one_zmod hq0 hact_cast.symm

/-- Weight `w_z(n) = max(1/n - 1/z, 0)` from Liu Section 5 (p. 29). -/
noncomputable def rieszWeight (z : ℝ) (n : ℕ) : ℝ :=
  max ((n : ℝ)⁻¹ - z⁻¹) 0

/-- Two-scale parameter `κ_τ = a/x` on `T` and `a/x1` off `T` (Liu Section 2.3, p. 14). -/
noncomputable def kappaWeight {q1 : ℕ} [NeZero q1] (T : Finset (ZMod q1)ˣ)
    (a x x1 : ℝ) (τ : (ZMod q1)ˣ) : ℝ :=
  if τ ∈ T then a / x else a / x1

/-- Liu's exact Section 5 (`p. 29`) cyclotomic-fibre weight sum identity:
`∑_{τ ∈ Φ_a} max(a/n - κ_{⟨-n⟩τ}, 0) = a |Φ_a| w_{x1}(n) + 1_{n ≡ 1 (mod q0)} a |T| (w_x(n) - w_{x1}(n))`. -/
theorem fibre_riesz_weight_sum {q0 q1 : ℕ} [NeZero q1] (hq0 : 3 ≤ q0)
    (hdiv : q0 ∣ q1) (hprimes : ∀ p : ℕ, p.Prime → p ∣ q1 → p ∣ q0)
    {T : Finset (ZMod q1)ˣ} (hT : T ⊆ negFibre q0 q1)
    {a x x1 : ℝ} (ha : 0 ≤ a) {n : ℕ} :
    ∑ τ ∈ phiA q0 q1, max (a / (n : ℝ) - kappaWeight T a x x1 (fibreAct q1 n τ)) 0 =
      a * ((phiA q0 q1).card : ℝ) * rieszWeight x1 n +
        if n % q0 = 1 then a * (T.card : ℝ) * (rieszWeight x n - rieszWeight x1 n) else 0 := by
  have hterm : ∀ τ : (ZMod q1)ˣ,
      max (a / (n : ℝ) - kappaWeight T a x x1 (fibreAct q1 n τ)) 0 =
        if fibreAct q1 n τ ∈ T then a * rieszWeight x n else a * rieszWeight x1 n := by
    intro τ
    by_cases hmem : fibreAct q1 n τ ∈ T
    · simp only [kappaWeight, hmem, ↓reduceIte, rieszWeight]
      rw [show a / (n : ℝ) - a / x = a * ((n : ℝ)⁻¹ - x⁻¹) by ring]
      rw [← mul_zero a, ← mul_max_of_nonneg _ _ ha]
      simp
    · simp only [kappaWeight, hmem, ↓reduceIte, rieszWeight]
      rw [show a / (n : ℝ) - a / x1 = a * ((n : ℝ)⁻¹ - x1⁻¹) by ring]
      rw [← mul_zero a, ← mul_max_of_nonneg _ _ ha]
      simp
  simp_rw [hterm]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hhit := fibre_hit_count hq0 hdiv hprimes hT n
  have hcompl :
      ((phiA q0 q1).filter (fun τ => fibreAct q1 n τ ∈ T)).card +
        ((phiA q0 q1).filter (fun τ => fibreAct q1 n τ ∉ T)).card =
      (phiA q0 q1).card :=
    Finset.card_filter_add_card_filter_not (s := phiA q0 q1) (p := fun τ => fibreAct q1 n τ ∈ T)
  by_cases hn : n % q0 = 1
  · simp only [hn, ↓reduceIte] at hhit ⊢
    have hsub :
        (((phiA q0 q1).filter (fun τ => fibreAct q1 n τ ∉ T)).card : ℝ) =
          ((phiA q0 q1).card : ℝ) - (T.card : ℝ) := by
      have hh : T.card + ((phiA q0 q1).filter (fun τ => fibreAct q1 n τ ∉ T)).card =
          (phiA q0 q1).card := by linarith
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hh
      push_cast at hcast
      linarith
    rw [hhit, hsub]
    ring
  · simp only [hn, ↓reduceIte] at hhit ⊢
    have hfull :
        (((phiA q0 q1).filter (fun τ => fibreAct q1 n τ ∉ T)).card : ℝ) =
          ((phiA q0 q1).card : ℝ) := by
      have hh : ((phiA q0 q1).filter (fun τ => fibreAct q1 n τ ∉ T)).card = (phiA q0 q1).card := by
        omega
      exact_mod_cast hh
    rw [hhit, hfull]
    ring

/-- Kernel-verified arithmetic facts for Liu's Section 2.1 / Proposition 47.1
parameters `q0 = 18480` and `d0 = 9239`. -/
theorem liu_modulus_facts :
    Nat.totient 18480 = 3840 ∧
      8 ∣ 18480 ∧
      9239 % 8 = 7 ∧
      Nat.Coprime 9239 18480 ∧
      Nat.Prime 9239 ∧
      64 * Nat.totient 18480 + 3 = 245763 := by
  have h18480 : 18480 = 2 ^ 4 * (3 * (5 * (7 * 11))) := by norm_num
  have htot : Nat.totient 18480 = 3840 := by
    rw [h18480]
    rw [Nat.totient_mul (by decide)]
    rw [Nat.totient_mul (by decide)]
    rw [Nat.totient_mul (by decide)]
    rw [Nat.totient_mul (by decide)]
    rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    rw [Nat.totient_prime (by decide)]
    rw [Nat.totient_prime (by decide)]
    rw [Nat.totient_prime (by decide)]
    rw [Nat.totient_prime (by decide)]
    norm_num
  refine ⟨htot, by norm_num, by norm_num, by decide, by norm_num, ?_⟩
  rw [htot]

end BaiyingLiu.CyclotomicFibre
