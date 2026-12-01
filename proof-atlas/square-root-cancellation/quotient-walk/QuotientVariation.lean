import QuotientCells
import QuotientFamilies

open Finset PrimeSwitch.QuotientFamilies QuotientCells

namespace QuotientVariation

/-- Products of at least one admissible ordered pair. -/
noncomputable def occupied (B : ℕ) : Finset ℕ :=
  (range (B^2+1)).filter fun t => (orderedPairs B t).Nonempty

def endpoints (B t : ℕ) : ℕ × ℕ := (B^2/t, lower B/t)

noncomputable def classes (B : ℕ) := (occupied B).image (endpoints B)

/-- One signed increment of the quotient walk, grouped by both endpoints. -/
noncomputable def classStep (B : ℕ) (q : ℕ × ℕ) : ℤ :=
  ∑ t ∈ (occupied B).filter (fun t => endpoints B t = q),
    -signedMultiplicity B t * (kernel B t : ℤ)

noncomputable def movement (B : ℕ) (sign : ℤ) : ℕ :=
  ∑ q ∈ classes B, (sign * classStep B q).toNat

noncomputable def downward (B : ℕ) := movement B (-1)
noncomputable def upward (B : ℕ) := movement B 1

theorem mem_occupied_of_nonzero {B t : ℕ} (h : signedMultiplicity B t ≠ 0) :
    t ∈ occupied B := by
  have hn : (orderedPairs B t).Nonempty := by
    by_contra! hempty
    exact h (by simp [signedMultiplicity, hempty])
  obtain ⟨⟨a,b⟩, hab⟩ := hn
  obtain ⟨hm, _, ha, hb, _⟩ := mem_filter.mp hab
  have he := (Nat.mem_divisorsAntidiagonal.mp hm).1
  have ht : t ≤ B^2 := by
    rw [← he, pow_two]
    exact Nat.mul_le_mul ha hb
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨(a,b), hab⟩⟩

theorem odd_of_occupied {B t : ℕ} (h : t ∈ occupied B) : Odd t := by
  obtain ⟨⟨a,b⟩, hab⟩ := (mem_filter.mp h).2
  obtain ⟨hm, _, _, _, _, ha, hb, _⟩ := mem_filter.mp hab
  have he := (Nat.mem_divisorsAntidiagonal.mp hm).1
  have oddFactor {n : ℕ} (hn : n.Coprime 6) : Odd n :=
    Nat.coprime_two_right.mp (hn.coprime_dvd_right (by decide : 2 ∣ 6))
  exact he ▸ (oddFactor ha).mul (oddFactor hb)

theorem singleton_step {B t : ℕ} (hb : 100 ≤ B) (ht : t ∈ occupied B) (hw : 5*t ≤ 6*B) :
    classStep B (endpoints B t) = -signedMultiplicity B t * (kernel B t : ℤ) := by
  have hf : (occupied B).filter (fun z => endpoints B z = endpoints B t) = {t} := by
    ext z
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz, he⟩
      exact (isolate_odd_product hb (odd_of_occupied ht) (odd_of_occupied hz) hw
        (congrArg Prod.fst he.symm)).symm
    · rintro rfl
      exact ⟨ht, rfl⟩
  rw [classStep, hf, sum_singleton]

theorem five_step {B p : ℕ} (hb : 100 ≤ B) (hp : p.Prime) (h7 : 7 < p)
    (hl : B < 5*p) (hh : 5*(5*p) ≤ 6*B) :
    classStep B (endpoints B (5*p)) = -2 * (kernel B (5*p) : ℤ) := by
  have hm := signedMultiplicity_five_mul hp h7 hl hh
  rw [singleton_step hb (mem_occupied_of_nonzero (by rw [hm]; decide)) hh, hm]

theorem thirtyfive_step {B p : ℕ} (hb : 100 ≤ B) (hp : p.Prime) (h7 : 7 < p)
    (hl : B < 35*p) (hh : 5*(35*p) ≤ 6*B) :
    classStep B (endpoints B (35*p)) = 6 * (kernel B (35*p) : ℤ) := by
  have hm := signedMultiplicity_thirtyfive_mul hp h7 hl hh
  rw [singleton_step hb (mem_occupied_of_nonzero (by rw [hm]; decide)) hh, hm, neg_neg]

/-- A prime-indexed family gives distinct occupied classes throughout the
short window. The bound charges each class to its own signed movement. -/
private theorem family_bound {B d m : ℕ} (hb : 100 ≤ B) (hd : 0 < d)
    (sign : ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, B < d*p ∧ 5*(d*p) ≤ 6*B ∧ signedMultiplicity B (d*p) ≠ 0 ∧
      sign * (-signedMultiplicity B (d*p)) = (m : ℤ)) :
    m * P.card * B ≤ 10 * movement B sign := by
  let key := fun p => endpoints B (d*p)
  have occupied' p (hp : p ∈ P) := mem_occupied_of_nonzero (hP p hp).2.2.1
  have hi : Set.InjOn key P := by
    intro p hp r hr he
    exact Nat.eq_of_mul_eq_mul_left hd (isolate_odd_product hb
      (odd_of_occupied (occupied' p hp)) (odd_of_occupied (occupied' r hr))
      (hP p hp).2.1 (congrArg Prod.fst he))
  have hsub : P.image key ⊆ classes B := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_image_of_mem _ (occupied' p hp)
  have hpoint p (hp : p ∈ P) :
      m*B ≤ 10 * (sign * classStep B (key p)).toNat := by
    obtain ⟨hlo, hhi, _, hs⟩ := hP p hp
    change m*B ≤ 10 * (sign * classStep B (endpoints B (d*p))).toNat
    rw [singleton_step hb (occupied' p hp) hhi, ← mul_assoc, hs, ← Nat.cast_mul,
      Int.toNat_natCast]
    have hk := Nat.mul_le_mul_left m (kernel_lower hb (by omega : 0 < d*p) hhi)
    simpa only [Nat.mul_left_comm m 10] using hk
  calc
    m * P.card * B = ∑ _p ∈ P, m*B := by simp; ring
    _ ≤ ∑ p ∈ P, 10 * (sign * classStep B (key p)).toNat := sum_le_sum hpoint
    _ = 10 * ∑ q ∈ P.image key, (sign * classStep B q).toNat := by rw [sum_image hi, mul_sum]
    _ ≤ 10 * movement B sign := Nat.mul_le_mul_left 10 (sum_le_sum_of_subset hsub)

theorem downward_bound {B : ℕ} (hb : 100 ≤ B) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 7 < p ∧ B < 5*p ∧ 5*(5*p) ≤ 6*B) :
    2 * P.card * B ≤ 10 * downward B := by
  apply family_bound (d := 5) hb (by decide)
  intro p hp
  obtain ⟨hpp, h7, hl, hh⟩ := hP p hp
  rw [signedMultiplicity_five_mul hpp h7 hl hh]
  exact ⟨hl, hh, by decide, by decide⟩

theorem upward_bound {B : ℕ} (hb : 100 ≤ B) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 7 < p ∧ B < 35*p ∧ 5*(35*p) ≤ 6*B) :
    6 * P.card * B ≤ 10 * upward B := by
  apply family_bound (d := 35) hb (by decide)
  intro p hp
  obtain ⟨hpp, h7, hl, hh⟩ := hP p hp
  rw [signedMultiplicity_thirtyfive_mul hpp h7 hl hh]
  exact ⟨hl, hh, by decide, by decide⟩

end QuotientVariation
