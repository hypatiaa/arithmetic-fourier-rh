import SectorInterference

namespace FareyComposite
open Finset
open scoped Classical
noncomputable section

variable {q r s d : ℕ} [NeZero q] [NeZero r] [NeZero s] [NeZero d]

omit [NeZero q] [NeZero d] in
theorem odd_changeLevel_iff (hd : d ∣ q) (ψ : DirichletCharacter ℂ d) :
    (ψ.changeLevel hd).Odd ↔ ψ.Odd := by
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd (a := (-1 : ℤ))
    ⟨-1, 0, by simp⟩
  push_cast at h
  simp only [DirichletCharacter.Odd, h]

omit [NeZero r] in
theorem twistSum_deflates (N g : ℕ) (ψ : DirichletCharacter ℂ r) :
    twistSum N g ψ = twistSum (N/g) 1 ψ := by
  simp only [twistSum, Nat.div_one, one_mul, Nat.div_div_eq_div_mul]

def twistAmplitude (Y : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  characterWeight ψ * twistSum Y 1 ψ

/-- Injectivity of character lifting selects just one lower-level twist. -/
theorem lifted_sector (N g : ℕ) (hg : 0 < g) (hq : g*r = q) (hr : r ∣ q)
    (ψ : DirichletCharacter ℂ r) :
    sectorAmplitude N g (ψ.changeLevel hr) = twistAmplitude (N/g) ψ := by
  rw [sectorAmplitude_eq_twists N g hg hq]
  simp only [(DirichletCharacter.changeLevel_injective (R := ℂ) hr).eq_iff,
    sum_ite_eq', mem_univ, ite_true, twistAmplitude, twistSum_deflates N g]

omit [NeZero d] in
/-- Remove ambient characters whose conductors cannot divide the shared level,
and enumerate every remaining odd character once, by its unique lift. -/
theorem sum_odd_descends (hd : d ∣ q) (F : DirichletCharacter ℂ q → ℝ)
    (hz : ∀ χ, ¬χ.conductor ∣ d → F χ = 0) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd, F χ =
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
      F (ψ.changeLevel hd) := by
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd
  let lift := DirichletCharacter.changeLevel (R := ℂ) hd
  let T := (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd
  have hi := DirichletCharacter.changeLevel_injective (R := ℂ) hd
  change ∑ χ ∈ T, F χ = ∑ ψ ∈ S, F (lift ψ)
  calc
    _ = ∑ χ ∈ S.image lift, F χ := by
      symm
      apply sum_subset
      · intro χ hχ
        obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp hχ
        exact mem_filter.mpr ⟨mem_univ _, (odd_changeLevel_iff hd ψ).2 (mem_filter.mp hψ).2⟩
      · intro χ hχ hn
        apply hz χ
        intro hf
        have hfac := (χ.mem_conductorSet_iff_conductor_dvd hd).2 hf
        obtain ⟨_,ψ,he⟩ := hfac
        apply hn
        refine mem_image.mpr ⟨ψ, mem_filter.mpr ⟨mem_univ _, ?_⟩, he.symm⟩
        exact (odd_changeLevel_iff hd ψ).1 (he ▸ (mem_filter.mp hχ).2)
    _ = _ := sum_image (fun _ _ _ _ h => hi h)

omit [NeZero d] in
/-- The full signed interference at q is evaluated on the odd characters of
d=gcd(r,s). Only the two lower-level Mertens twists remain in each summand. -/
theorem sector_cross_eq_common_twists (N g h : ℕ) (hg : 0 < g) (hh : 0 < h)
    (hgr : g*r = q) (hhs : h*s = q) (hd : r.gcd s = d) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ) =
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
      crossEnergy (twistAmplitude (N/g) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_left r s)))
        (twistAmplitude (N/h) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_right r s))) := by
  have dr : d ∣ r := hd ▸ Nat.gcd_dvd_left r s
  have ds : d ∣ s := hd ▸ Nat.gcd_dvd_right r s
  have rq : r ∣ q := hgr ▸ dvd_mul_left r g
  have sq : s ∣ q := hhs ▸ dvd_mul_left s h
  have hg' : g ∈ q.divisors := Nat.mem_divisors.mpr ⟨⟨r,hgr.symm⟩, NeZero.ne q⟩
  have hh' : h ∈ q.divisors := Nat.mem_divisors.mpr ⟨⟨s,hhs.symm⟩, NeZero.ne q⟩
  have eqg : q/g = r := by rw [← hgr, Nat.mul_div_right _ hg]
  have eqh : q/h = s := by rw [← hhs, Nat.mul_div_right _ hh]
  rw [sum_odd_descends (dr.trans rq)]
  · apply sum_congr rfl
    intro ψ _
    congr 1
    · rw [DirichletCharacter.changeLevel_trans ψ dr rq, lifted_sector N g hg hgr]
    · rw [DirichletCharacter.changeLevel_trans ψ ds sq, lifted_sector N h hh hhs]
  · intro χ hc
    rw [crossEnergy_eq, sector_pair_zero_of_no_common_conductor N g h hg' hh' χ
      (by simpa only [eqg, eqh, hd] using hc)]
    simp

end
end FareyComposite
