import LiuProp9_4DiscreteSeries

/-!
# Local p-adic Cartan Shifts, 18480 Split Locus, and Dyadic Lift Obstructions

Formalizes the finite-dimensional and arithmetic local theorems probed via
`fvlt-fourier v0.7.0` (`padic_cartan_coset_probe`):

1. `liu_18480_all_small_primes_split`: any modulus/discriminant parameter `d : ℤ` with
   `d % 18480 = 9239` satisfies `-d ≡ 1 (mod 8)` and `-d ≡ 1 (mod p)` for `p ∈ {3, 5, 7, 11}`,
   so all five small prime factors of `18480` lie in the split locus of `ℚ(√(-d))`.
2. `dyadic_gaussian_hyperbolic_lift_obstruction`: at the ramified dyadic prime `p = 2` for
   `ℤ[i]` (`D = -4`), any integral lift `(1 + 2a₁ + 2a₂i, 1 + 2c₁ + 2c₂i)` of the residual
   isotropic vector `(1, 1) ∈ (ℤ[i]/2ℤ[i])²` has Hermitian norm congruent to `2 (mod 4)` and
   never `0 (mod 4)`, explaining the proper reduction image `12 < 48` observed in `padic_lift_tests`.
3. `split_gl_translation_length_nonneg` & `split_gl_translation_length_eq_linear`:
   exact positivity and linear-weight formula `∑ j, (r - 1 - 2j) * e j` for the Iwahori–Cartan
   translation length `∑_{a < b} (e a - e b)` when `Antitone e`.
4. `iwahori_cartan_volume_duality`: Haar duality `(vI / p^L) * (vI * p^L) = vI^2` and index `p^L`
   between `I ∩ t I t⁻¹` and `I t I` (`split_iwahori.py`).
5. `iwahori_root_threshold_pos_of_cut`: links `RHAssembly.Prop9_4.cartan_conjugation_unipotent_cut`
   directly to the Iwahori–Cartan root valuation threshold `(if b < a then 1 else 0) + max 0 (e a - e b) ≥ 1`.

Prepared by `vision` (Antigravity / Gemini) for `saphir`. Zero RH or GRH assumptions.
-/

noncomputable section

namespace RHAssembly.PadicCartan

open scoped BigOperators

/-- For any `d : ℤ` with `d ≡ 9239 (mod 18480)`, `-d` is congruent to `1` modulo `8, 3, 5, 7, 11`.
Thus every prime dividing `18480 = 8 * 3 * 5 * 7 * 11` splits in `ℚ(√(-d))`. -/
theorem liu_18480_all_small_primes_split {d : ℤ} (hd : d % 18480 = 9239) :
    (-d) % 8 = 1 ∧ (-d) % 3 = 1 ∧ (-d) % 5 = 1 ∧ (-d) % 7 = 1 ∧ (-d) % 11 = 1 := by
  omega

/-- Dyadic lift obstruction in `U(2; ℤ[i]/4ℤ[i])`:
for all `a₁ a₂ c₁ c₂ : ℤ`, the Hermitian norm
`2 * Re(conj(1 + 2a₁ + 2a₂ i) * (1 + 2c₁ + 2c₂ i)) = 2 * ((1 + 2a₁)(1 + 2c₁) + (2a₂)(2c₂))`
is congruent to `2 (mod 4)` and therefore never divisible by `4`. -/
theorem dyadic_gaussian_hyperbolic_lift_obstruction (a₁ a₂ c₁ c₂ : ℤ) :
    (2 * ((1 + 2 * a₁) * (1 + 2 * c₁) + (2 * a₂) * (2 * c₂))) % 4 = 2 ∧
      ¬ ((4 : ℤ) ∣ 2 * ((1 + 2 * a₁) * (1 + 2 * c₁) + (2 * a₂) * (2 * c₂))) := by
  have hdecomp :
      2 * ((1 + 2 * a₁) * (1 + 2 * c₁) + (2 * a₂) * (2 * c₂)) =
        4 * (a₁ + c₁ + 2 * a₁ * c₁ + 2 * a₂ * c₂) + 2 := by
    ring
  rw [hdecomp]
  omega

/-- Positive-root Iwahori–Cartan translation length `∑_{a < b} (e a - e b)`. -/
def translationLength {r : ℕ} (e : Fin r → ℤ) : ℤ :=
  ∑ a : Fin r, ∑ b : Fin r, if a < b then e a - e b else 0

/-- For dominant (nonincreasing) Cartan exponents `e`, `translationLength e ≥ 0`. -/
theorem split_gl_translation_length_nonneg {r : ℕ} (e : Fin r → ℤ) (hdec : Antitone e) :
    0 ≤ translationLength e := by
  dsimp [translationLength]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs with hab
  · have hle : e b ≤ e a := hdec hab.le
    omega
  · exact le_rfl

private theorem card_filter_lt_fin (r : ℕ) (j : Fin r) :
    (Finset.univ.filter fun a : Fin r => a < j).card = j.val := by
  have himg :
      (Finset.univ.filter fun a : Fin r => a < j).image Fin.val = Finset.range j.val := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, lt_trans hx j.isLt⟩, hx, rfl⟩
  rw [← Finset.card_range j.val, ← himg, Finset.card_image_of_injective _ Fin.val_injective]

private theorem card_filter_gt_fin (r : ℕ) (j : Fin r) :
    (Finset.univ.filter fun b : Fin r => j < b).card = r - 1 - j.val := by
  have hdisj1 : Disjoint (Finset.univ.filter fun a : Fin r => a < j) ({j} : Finset (Fin r)) := by
    rw [Finset.disjoint_singleton_right]
    simp
  have hpart :
      (Finset.univ.filter fun a : Fin r => a < j) ∪ ({j} : Finset (Fin r)) ∪
          (Finset.univ.filter fun b : Fin r => j < b) =
        Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
      true_and, iff_true]
    rcases lt_trichotomy x j with h | h | h <;> simp [h]
  have hdisj2 :
      Disjoint ((Finset.univ.filter fun a : Fin r => a < j) ∪ ({j} : Finset (Fin r)))
        (Finset.univ.filter fun b : Fin r => j < b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
      true_and] at hx1 hx2
    rcases hx1 with hlt | rfl
    · exact absurd (lt_trans hlt hx2) (lt_irrefl x)
    · exact absurd hx2 (lt_irrefl x)
  have hcard :
      (Finset.univ.filter fun a : Fin r => a < j).card + 1 +
          (Finset.univ.filter fun b : Fin r => j < b).card =
        r := by
    have hu := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hu
    exact hu
  rw [card_filter_lt_fin] at hcard
  have hlt : j.val < r := j.isLt
  omega

/-- Exact linear-weight identity for `translationLength`:
`∑_{a < b} (e a - e b) = ∑ j : Fin r, (r - 1 - 2 * j) * e j`. -/
theorem split_gl_translation_length_eq_linear {r : ℕ} (e : Fin r → ℤ) :
    translationLength e = ∑ j : Fin r, ((r : ℤ) - 1 - 2 * (j.val : ℤ)) * e j := by
  dsimp [translationLength]
  have hsplit :
      (∑ a : Fin r, ∑ b : Fin r, if a < b then e a - e b else 0) =
        (∑ a : Fin r, ∑ b : Fin r, if a < b then e a else 0) -
          (∑ a : Fin r, ∑ b : Fin r, if a < b then e b else 0) := by
    have hpt :
        ∀ a b : Fin r,
          (if a < b then e a - e b else 0) =
            (if a < b then e a else 0) - (if a < b then e b else 0) := by
      intro a b
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib]
  rw [hsplit, Finset.sum_comm (f := fun a b => if a < b then e b else (0 : ℤ)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpos :
      (∑ b : Fin r, if j < b then e j else 0) =
        ((Finset.univ.filter fun b : Fin r => j < b).card : ℤ) * e j := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hneg :
      (∑ a : Fin r, if a < j then e j else 0) =
        ((Finset.univ.filter fun a : Fin r => a < j).card : ℤ) * e j := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hpos, hneg, card_filter_gt_fin, card_filter_lt_fin, ← sub_mul]
  have hlt : j.val < r := j.isLt
  have hcoef : ((r - 1 - j.val : ℕ) : ℤ) - (j.val : ℤ) = (r : ℤ) - 1 - 2 * (j.val : ℤ) := by
    omega
  rw [hcoef]

/-- Exact Iwahori–Cartan Haar volume duality (`split_iwahori.py`):
`(vI / p^L) * (vI * p^L) = vI^2` and `(vI * p^L) / vI = p^L`. -/
theorem iwahori_cartan_volume_duality {p vI : ℝ} (hp : p ≠ 0) (hv : vI ≠ 0) (L : ℕ) :
    (vI / p ^ L) * (vI * p ^ L) = vI ^ 2 ∧ (vI * p ^ L) / vI = p ^ L := by
  have hpL : p ^ L ≠ 0 := pow_ne_zero L hp
  constructor <;> field_simp [hpL, hv]

/-- Iwahori–Cartan root valuation threshold at coordinate `(a, b)` for dominant `e`:
`(if b < a then 1 else 0) + max 0 (e a - e b)` (`split_iwahori.py`). -/
def iwahoriRootThreshold {r : ℕ} (e : Fin r → ℤ) (a b : Fin r) : ℤ :=
  (if b < a then 1 else 0) + max 0 (e a - e b)

/-- At lower roots (`b < a`), the Iwahori base already contributes `≥ 1`; at positive roots separated
by a strict Cartan cut `a ≤ i < b`, `RHAssembly.Prop9_4.cartan_conjugation_unipotent_cut` forces the
threshold to be `≥ 1`. -/
theorem iwahori_root_threshold_pos_of_cut
    {r : ℕ} (e : Fin r → ℤ) (hdec : Antitone e)
    (i : Fin r) (hcut : ∀ j : Fin r, i < j → e j < e i) {a b : Fin r}
    (hloc : b < a ∨ (a ≤ i ∧ i < b)) :
    1 ≤ iwahoriRootThreshold e a b := by
  dsimp [iwahoriRootThreshold]
  rcases hloc with hba | ⟨ha, hb⟩
  · simp [hba]
  · have hshift := RHAssembly.Prop9_4.cartan_conjugation_unipotent_cut e hdec i hcut ha hb
    have hbase : (0 : ℤ) ≤ if b < a then 1 else 0 := by split_ifs <;> omega
    have hmax : e a - e b ≤ max (0 : ℤ) (e a - e b) := le_max_right 0 _
    omega

end RHAssembly.PadicCartan
