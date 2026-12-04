import CompositeSectors

namespace FareyComposite
open Finset
open scoped Classical
noncomputable section
variable {q : ℕ} [NeZero q]

def sectorAmplitude (N g : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ k ∈ (Icc 1 N).filter (fun k => k.gcd q = g),
    (mertens (N/k) : ℂ) * reducedTerm k χ

theorem coefficient_eq_sector_sum (N : ℕ) (χ : DirichletCharacter ℂ q) :
    coefficient (rankError N) χ = ∑ g ∈ q.divisors, sectorAmplitude N g χ := by
  rw [coefficient_eq_reduced_terms]
  symm
  exact sum_fiberwise_of_maps_to (fun k _ => Nat.mem_divisors.mpr
    ⟨Nat.gcd_dvd_right k q, NeZero.ne q⟩) _

theorem jointEnergy_eq_sector_sum (N : ℕ) :
    jointEnergy q N = ∑ χ : DirichletCharacter ℂ q,
      ‖∑ g ∈ q.divisors, sectorAmplitude N g χ‖ ^ 2 := by
  rw [← all_components_energy]
  simp_rw [coefficient_eq_sector_sum]

private theorem row_reflection (k : ℕ) (χ : DirichletCharacter ℂ q) :
    coefficient (floorError k) χ + χ (-1) * coefficient (floorError k) χ =
      coefficient (fun _ : (ZMod q)ˣ => if q ∣ k then 0 else -1) χ := by
  have h (a : (ZMod q)ˣ) : floorError k a + floorError k ((-1)*a) =
      (if q ∣ k then 0 else -1 : ℂ) := by
    simp only [floorError_eq_residueWeight, neg_one_mul, Units.val_neg, mul_neg]
    by_cases hd : q ∣ k
    · simp [hd, (ZMod.natCast_eq_zero_iff k q).mpr hd, residueWeight]
    · have hn : (k : ZMod q) * a ≠ 0 := by
        intro hz
        have hh := congrArg (fun x : ZMod q => x * ↑a⁻¹) hz
        simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at hh
        exact hd ((ZMod.natCast_eq_zero_iff k q).mp hh)
      simp only [hd, ite_false, residueWeight, ZMod.neg_val, ite_eq_right hn,
        Nat.cast_sub (ZMod.val_lt _).le]
      have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
      field_simp
      ring
  calc
    _ = coefficient (floorError k) χ + coefficient
        (fun a : (ZMod q)ˣ => floorError k ((-1)*a)) χ := by
          rw [coefficient_translate]; rfl
    _ = coefficient (fun a => floorError k a + floorError k ((-1)*a)) χ := by
          simp only [coefficient, add_mul, sum_add_distrib, mul_add]
    _ = _ := by simp_rw [h]

theorem nonprincipal_even_coefficient (N : ℕ) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (he : χ.Even) : coefficient (rankError N) χ = 0 := by
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  have hc (z : ℂ) : coefficient (fun _ : (ZMod q)ˣ => z) χ = 0 :=
    eq_zero_of_mul_eq_self_left hu
      (coefficient_translate (fun _ : (ZMod q)ˣ => z) u χ).symm
  have row (k : ℕ) : coefficient (floorError k) χ = 0 := by
    have h := row_reflection k χ
    rw [show χ (-1) = 1 from he, one_mul, hc] at h
    linear_combination h / 2
  rw [coefficient_eq_mertens_rows]
  simp [row]


private theorem mertens_row_sum (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (mertens (N/k) : ℂ) = if 0 < N then 1 else 0 := by
  by_cases hn : 0 < N
  · have h := TwistedFarey.coeff_sum (1 : DirichletCharacter ℂ 1) N hn
    have h1 (k : ℕ) : (1 : DirichletCharacter ℂ 1) k = 1 := by
      rw [Subsingleton.elim (k : ZMod 1) 1, map_one]
    simpa [hn, TwistedFarey.coeff, TwistedFarey.mertens, h1, mertens] using h
  · have : N = 0 := by omega
    simp [this]

private theorem mertens_multiple_rows (N : ℕ) :
    ∑ k ∈ (Finset.Icc 1 N).filter (q ∣ ·), (mertens (N/k) : ℂ) =
      ∑ j ∈ Finset.Icc 1 (N/q), (mertens ((N/q)/j) : ℂ) := by
  classical
  have hp := (Nat.pos_of_ne_zero (NeZero.ne q))
  symm
  apply Finset.sum_bij (fun j _ => q * j)
  · intro j hj
    obtain ⟨hj1,hjn⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp hj1,
      by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hjn⟩, dvd_mul_right ..⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp hab
  · intro a ha
    obtain ⟨ha, ⟨j,rfl⟩⟩ := Finset.mem_filter.mp ha
    obtain ⟨hpos,hle⟩ := Finset.mem_Icc.mp ha
    refine ⟨j, Finset.mem_Icc.mpr ⟨?_,?_⟩, rfl⟩
    · by_contra! hj
      simp_all
    · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hle)
  · intro j _
    rw [Nat.div_div_eq_div_mul]

theorem principal_coefficient (N : ℕ) :
    coefficient (rankError N) (1 : DirichletCharacter ℂ q) =
      if 0 < N ∧ N < q then -(1/2) else 0 := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have ht : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hc (z : ℂ) : coefficient (fun _ : (ZMod q)ˣ => z) (1 : DirichletCharacter ℂ q) = z := by
    simp [coefficient, MulChar.one_apply_coe, ZMod.card_units_eq_totient, ht]
  have row (k : ℕ) : (mertens (N/k) : ℂ) * coefficient (floorError k) (1 : DirichletCharacter ℂ q) =
      (-(1/2) : ℂ) * ((mertens (N/k) : ℂ) - (if q ∣ k then (mertens (N/k) : ℂ) else 0)) := by
    have h := row_reflection k (1 : DirichletCharacter ℂ q)
    rw [show (1 : DirichletCharacter ℂ q) (-1) = 1 from
      MulChar.one_apply_coe (-1 : (ZMod q)ˣ), one_mul, hc] at h
    split_ifs at h ⊢ with hd <;> linear_combination (mertens (N/k) : ℂ) * h / 2
  rw [coefficient_eq_mertens_rows]
  simp_rw [row]
  rw [← mul_sum, sum_sub_distrib, ← sum_filter, mertens_multiple_rows, mertens_row_sum, mertens_row_sum]
  by_cases hN : 0 < N
  · by_cases hlt : N < q
    · simp [hN, hlt, Nat.div_eq_of_lt hlt]
    · simp [hN, hlt, Nat.div_pos (by omega : q ≤ N) hq]
  · simp [show N = 0 by omega]

/-- Once the denominator is included, only odd ambient characters carry energy. -/
theorem jointEnergy_eq_odd_sectors (N : ℕ) (hN : q ≤ N) :
    jointEnergy q N = ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.Odd, ‖∑ g ∈ q.divisors, sectorAmplitude N g χ‖ ^ 2 := by
  classical
  rw [jointEnergy_eq_sector_sum]
  symm
  apply sum_subset (filter_subset ..)
  intro χ _ hχ
  have he := (DirichletCharacter.even_or_odd χ).resolve_right
    (by simpa only [mem_filter, mem_univ, true_and] using hχ)
  rw [← coefficient_eq_sector_sum]
  by_cases hp : χ = 1
  · subst χ
    simp [principal_coefficient, Nat.not_lt.mpr hN]
  · simp [nonprincipal_even_coefficient N χ hp he]

end
end FareyComposite

