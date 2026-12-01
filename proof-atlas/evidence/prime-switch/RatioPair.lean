import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Tauto

open ArithmeticFunction Finset

namespace PrimeSwitch.RatioPair

/-- The squarefree part of an interval with the prescribed coprimality filter. -/
def activeInterval (q lo hi : ℕ) : Finset ℕ :=
  (Ioc lo hi).filter fun m => m.Coprime q ∧ Squarefree m

theorem mem_activeInterval {q lo hi m : ℕ} : m ∈ activeInterval q lo hi ↔
    lo < m ∧ m ≤ hi ∧ m.Coprime q ∧ Squarefree m := by
  simp only [activeInterval, mem_filter, mem_Ioc, and_assoc]

theorem sum_activeInterval (q lo hi : ℕ) :
    ∑ m ∈ activeInterval q lo hi, moebius m =
      ∑ m ∈ (Ioc lo hi).filter (q.Coprime ·), moebius m := by
  apply sum_subset
  · intro m hm
    obtain ⟨hlo, hhi, hc, _⟩ := mem_activeInterval.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, hc.symm⟩
  · intro m hm hn
    obtain ⟨hm', hc⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm'
    exact moebius_eq_zero_of_not_squarefree fun hs => hn (mem_activeInterval.mpr ⟨hlo, hhi, hc.symm, hs⟩)

def band (X : ℕ) : Finset ℕ := activeInterval 30 (X / 2) X

def cofactorModulus : ℕ := 30 * 77 * 73

def interior (X : ℕ) : Finset ℕ := activeInterval cofactorModulus (X / 146) (X / 77)

def leftCofactors (X : ℕ) : Finset ℕ :=
  activeInterval cofactorModulus (X / 154) (X / 146)

def rightCofactors (X : ℕ) : Finset ℕ :=
  activeInterval cofactorModulus (X / 77) (X / 73)

def cofactors77 (X : ℕ) : Finset ℕ :=
  activeInterval cofactorModulus (X / 154) (X / 77)

def cofactors73 (X : ℕ) : Finset ℕ :=
  activeInterval cofactorModulus (X / 146) (X / 73)

def family77 (X : ℕ) : Finset ℕ := (cofactors77 X).image fun m => 77 * m

def family73 (X : ℕ) : Finset ℕ := (cofactors73 X).image fun m => 73 * m

def pairedBand (X : ℕ) : Finset ℕ :=
  ((interior X).image fun m => 77 * m) ∪ ((interior X).image fun m => 73 * m)

def unmatched (X : ℕ) : Finset ℕ := band X \ (family77 X ∪ family73 X)

private theorem cofactor_coprime {m : ℕ} (h : m.Coprime cofactorModulus) :
    m.Coprime 30 ∧ (77 : ℕ).Coprime m ∧ (73 : ℕ).Coprime m := by
  have h' : (30 * 77 * 73 : ℕ).Coprime m := h.symm
  obtain ⟨hab, h73⟩ := Nat.coprime_mul_iff_left.mp h'
  obtain ⟨h30, h77⟩ := Nat.coprime_mul_iff_left.mp hab
  exact ⟨h30.symm, h77, h73⟩

private theorem moebius_77 : moebius 77 = 1 := by
  change moebius (7 * 11) = 1
  rw [isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 7 11),
    moebius_apply_prime (by decide : Nat.Prime 7),
    moebius_apply_prime (by decide : Nat.Prime 11)]
  decide

theorem moebius_77_mul {m : ℕ} (h : m.Coprime cofactorModulus) :
    moebius (77 * m) = moebius m := by
  rw [isMultiplicative_moebius.map_mul_of_coprime (cofactor_coprime h).2.1,
    moebius_77, one_mul]

theorem moebius_73_mul {m : ℕ} (h : m.Coprime cofactorModulus) :
    moebius (73 * m) = -moebius m := by
  rw [isMultiplicative_moebius.map_mul_of_coprime (cofactor_coprime h).2.2,
    moebius_apply_prime (by decide : Nat.Prime 73), neg_one_mul]

private theorem mem_band_scale77 {X m : ℕ} (h : m.Coprime cofactorModulus)
    (hs : Squarefree m) : 77 * m ∈ band X ↔ X / 154 < m ∧ m ≤ X / 77 := by
  have hc : (77 * m).Coprime 30 :=
    Nat.coprime_mul_iff_left.mpr ⟨by decide, (cofactor_coprime h).1⟩
  have hsq : Squarefree (77 * m) := moebius_ne_zero_iff_squarefree.mp (by
    rw [moebius_77_mul h]
    exact moebius_ne_zero_iff_squarefree.mpr hs)
  simp only [band, mem_activeInterval, hsq, and_true]
  omega

private theorem mem_band_scale73 {X m : ℕ} (h : m.Coprime cofactorModulus)
    (hs : Squarefree m) : 73 * m ∈ band X ↔ X / 146 < m ∧ m ≤ X / 73 := by
  have hc : (73 * m).Coprime 30 :=
    Nat.coprime_mul_iff_left.mpr ⟨by decide, (cofactor_coprime h).1⟩
  have hsq : Squarefree (73 * m) := moebius_ne_zero_iff_squarefree.mp (by
    rw [moebius_73_mul h, neg_ne_zero]
    exact moebius_ne_zero_iff_squarefree.mpr hs)
  simp only [band, mem_activeInterval, hsq, and_true]
  omega

theorem mem_family77 {X n : ℕ} : n ∈ family77 X ↔
    ∃ m, 77 * m = n ∧ m.Coprime cofactorModulus ∧ Squarefree m ∧ n ∈ band X := by
  simp only [family77, mem_image, cofactors77, mem_activeInterval]
  constructor
  · rintro ⟨m, ⟨hlo, hhi, hc, hsq⟩, rfl⟩
    exact ⟨m, rfl, hc, hsq, (mem_band_scale77 hc hsq).mpr ⟨hlo, hhi⟩⟩
  · rintro ⟨m, rfl, hc, hsq, hn⟩
    obtain ⟨hlo, hhi⟩ := (mem_band_scale77 hc hsq).mp hn
    exact ⟨m, ⟨hlo, hhi, hc, hsq⟩, rfl⟩

theorem mem_family73 {X n : ℕ} : n ∈ family73 X ↔
    ∃ m, 73 * m = n ∧ m.Coprime cofactorModulus ∧ Squarefree m ∧ n ∈ band X := by
  simp only [family73, mem_image, cofactors73, mem_activeInterval]
  constructor
  · rintro ⟨m, ⟨hlo, hhi, hc, hsq⟩, rfl⟩
    exact ⟨m, rfl, hc, hsq, (mem_band_scale73 hc hsq).mpr ⟨hlo, hhi⟩⟩
  · rintro ⟨m, rfl, hc, hsq, hn⟩
    obtain ⟨hlo, hhi⟩ := (mem_band_scale73 hc hsq).mp hn
    exact ⟨m, ⟨hlo, hhi, hc, hsq⟩, rfl⟩

theorem mem_unmatched {X n : ℕ} : n ∈ unmatched X ↔ n ∈ band X ∧
    ¬ (∃ m, (77 * m = n ∨ 73 * m = n) ∧ m.Coprime cofactorModulus ∧ Squarefree m) := by
  simp only [unmatched, mem_sdiff, mem_union, mem_family77, mem_family73]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    rintro ⟨m, hm | hm, hc, hs⟩
    · exact h (Or.inl ⟨m, hm, hc, hs, hn⟩)
    · exact h (Or.inr ⟨m, hm, hc, hs, hn⟩)
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    rintro (⟨m, hm, hc, hs, _⟩ | ⟨m, hm, hc, hs, _⟩)
    · exact h ⟨m, Or.inl hm, hc, hs⟩
    · exact h ⟨m, Or.inr hm, hc, hs⟩

/-- The cofactor intervals are exactly the relative locations of the two products. -/
theorem cofactor_locations {X m : ℕ} (h : m.Coprime cofactorModulus) (hs : Squarefree m) :
    (m ∈ interior X ↔ 77 * m ∈ band X ∧ 73 * m ∈ band X) ∧
    (m ∈ leftCofactors X ↔ 77 * m ∈ band X ∧ 73 * m ≤ X / 2) ∧
    (m ∈ rightCofactors X ↔ 73 * m ∈ band X ∧ X < 77 * m) := by
  simp only [interior, leftCofactors, rightCofactors, mem_activeInterval, hs, and_true,
    mem_band_scale77 h hs, mem_band_scale73 h hs]
  omega

private theorem scale_images_disjoint {s t : Finset ℕ}
    (hs : ∀ m ∈ s, m.Coprime cofactorModulus) :
    Disjoint (s.image fun m => 77 * m) (t.image fun m => 73 * m) := by
  rw [Finset.disjoint_left]
  intro n h77 h73
  obtain ⟨m, hm, rfl⟩ := mem_image.mp h77
  obtain ⟨r, _, hr⟩ := mem_image.mp h73
  have hdiv : 73 ∣ 77 * m := ⟨r, hr.symm⟩
  have hmdiv : 73 ∣ m := (Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime 73 77)).mp hdiv
  have hc := (cofactor_coprime (hs m hm)).2.2
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_left hmdiv] at hc
  omega

private theorem scale_injective {a : ℕ} (ha : 0 < a) :
    Function.Injective (fun m : ℕ => a * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left ha h

private theorem sum_image77 {s : Finset ℕ} (hs : ∀ m ∈ s, m.Coprime cofactorModulus) :
    ∑ n ∈ s.image (fun m => 77 * m), moebius n = ∑ m ∈ s, moebius m := by
  rw [sum_image (scale_injective (by decide : 0 < (77 : ℕ))).injOn]
  exact sum_congr rfl fun m hm => moebius_77_mul (hs m hm)

private theorem sum_image73 {s : Finset ℕ} (hs : ∀ m ∈ s, m.Coprime cofactorModulus) :
    ∑ n ∈ s.image (fun m => 73 * m), moebius n = -(∑ m ∈ s, moebius m) := by
  rw [sum_image (scale_injective (by decide : 0 < (73 : ℕ))).injOn, ← sum_neg_distrib]
  exact sum_congr rfl fun m hm => moebius_73_mul (hs m hm)

private theorem active_coprime {q lo hi m : ℕ} (h : m ∈ activeInterval q lo hi) : m.Coprime q :=
  (mem_activeInterval.mp h).2.2.1

theorem pairedBand_card (X : ℕ) : (pairedBand X).card = 2 * (interior X).card := by
  rw [pairedBand, card_union_of_disjoint
      (scale_images_disjoint (s := interior X) fun _ hm => active_coprime hm),
    card_image_of_injective _ (scale_injective (by decide : 0 < (77 : ℕ))),
    card_image_of_injective _ (scale_injective (by decide : 0 < (73 : ℕ)))]
  omega

theorem pairedBand_sum (X : ℕ) : ∑ n ∈ pairedBand X, moebius n = 0 := by
  rw [pairedBand, sum_union (scale_images_disjoint (s := interior X) fun _ hm => active_coprime hm),
    sum_image77 (s := interior X) (fun _ hm => active_coprime hm),
    sum_image73 (s := interior X) (fun _ hm => active_coprime hm),
    add_neg_cancel]

private theorem cofactors77_split (X : ℕ) :
    cofactors77 X = interior X ∪ leftCofactors X := by
  ext m
  simp only [cofactors77, interior, leftCofactors, mem_union, mem_activeInterval]
  have hr : (X / 154 < m ∧ m ≤ X / 77) ↔
      (X / 146 < m ∧ m ≤ X / 77) ∨ (X / 154 < m ∧ m ≤ X / 146) := by omega
  tauto

private theorem cofactors73_split (X : ℕ) :
    cofactors73 X = interior X ∪ rightCofactors X := by
  ext m
  simp only [cofactors73, interior, rightCofactors, mem_union, mem_activeInterval]
  have hr : (X / 146 < m ∧ m ≤ X / 73) ↔
      (X / 146 < m ∧ m ≤ X / 77) ∨ (X / 77 < m ∧ m ≤ X / 73) := by omega
  tauto

private theorem left_disjoint (X : ℕ) : Disjoint (interior X) (leftCofactors X) := by
  rw [Finset.disjoint_left]
  intro m hi hl
  have h₁ := (mem_activeInterval.mp hi).1
  have h₂ := (mem_activeInterval.mp hl).2.1
  exact (not_lt_of_ge h₂) h₁

private theorem right_disjoint (X : ℕ) : Disjoint (interior X) (rightCofactors X) := by
  rw [Finset.disjoint_left]
  intro m hi hr
  have h₁ := (mem_activeInterval.mp hi).2.1
  have h₂ := (mem_activeInterval.mp hr).1
  exact (not_lt_of_ge h₁) h₂

/-- The signed remainder consists of the unmatched terms and two coprime Möbius bands. -/
theorem band_sum_eq_unmatched_add_endpoints (X : ℕ) :
    ∑ n ∈ band X, moebius n =
      (∑ n ∈ unmatched X, moebius n) +
        (∑ m ∈ leftCofactors X, moebius m) - (∑ m ∈ rightCofactors X, moebius m) := by
  have hsub : family77 X ∪ family73 X ⊆ band X := by
    intro n hn
    rcases mem_union.mp hn with h | h
    · obtain ⟨_, _, _, _, hn'⟩ := mem_family77.mp h
      exact hn'
    · obtain ⟨_, _, _, _, hn'⟩ := mem_family73.mp h
      exact hn'
  rw [← sum_sdiff hsub (f := fun n => moebius n), ← unmatched,
    family77, family73, sum_union (scale_images_disjoint (s := cofactors77 X) fun _ hm => active_coprime hm),
    sum_image77 (s := cofactors77 X) (fun _ hm => active_coprime hm),
    sum_image73 (s := cofactors73 X) (fun _ hm => active_coprime hm),
    cofactors77_split, cofactors73_split, sum_union (left_disjoint X), sum_union (right_disjoint X)]
  omega

end PrimeSwitch.RatioPair
