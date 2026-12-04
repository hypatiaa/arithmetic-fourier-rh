import CompositeTransform

namespace FareyComposite
open Finset
open scoped ComplexConjugate
noncomputable section

variable {q r : ℕ} [NeZero q] [NeZero r]

theorem coefficient_character (ψ χ : DirichletCharacter ℂ q) :
    coefficient (fun a => ψ a) χ = if ψ = χ then 1 else 0 := by
  classical
  split_ifs with heq
  · subst ψ
    have h (a : (ZMod q)ˣ) : χ a * conj (χ a) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, χ.unit_norm_eq_one]; norm_num
    have ht : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
    simp [coefficient, h, ZMod.card_units_eq_totient, ht]
  · by_contra hn
    apply heq
    apply MulChar.ext
    intro u
    apply mul_right_cancel₀ hn
    rw [← coefficient_translate]
    simp only [coefficient, Units.val_mul, map_mul, mul_assoc, ← mul_sum]
    ring

/-- Pullback sums exactly those lower-level coefficients lifting to this character. -/
theorem coefficient_pullback (hr : r ∣ q) (f : (ZMod r)ˣ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    coefficient (fun a => f (ZMod.unitsMap hr a)) χ =
      ∑ ψ : DirichletCharacter ℂ r,
        if ψ.changeLevel hr = χ then coefficient f ψ else 0 := by
  classical
  have expand (a : (ZMod q)ˣ) : f (ZMod.unitsMap hr a) =
      ∑ ψ : DirichletCharacter ℂ r, coefficient f ψ * ψ.changeLevel hr a := by
    simpa only [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]
      using (inversion f (ZMod.unitsMap hr a)).symm
  conv_lhs => unfold coefficient
  simp_rw [expand, sum_mul, mul_assoc]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro ψ _
  rw [← mul_sum, mul_left_comm]
  change coefficient f ψ * coefficient (fun a => ψ.changeLevel hr a) χ = _
  rw [coefficient_character]
  split_ifs <;> simp

private theorem residue_nat (k : ℕ) (a : (ZMod q)ˣ) :
    floorError k a = -(((k * (a : ZMod q).val) % q : ℕ) : ℂ) / q := by
  rw [floorError_eq_residueWeight, residueWeight, ← ZMod.natCast_zmod_val (a : ZMod q),
    ← Nat.cast_mul, ZMod.val_natCast]
  simp

/-- The floor-error row at k=g*h and q=g*r comes from modulus r. -/
theorem row_reduces {g k h : ℕ} (hg : 0 < g) (hq : g*r = q) (hk : g*h = k)
    (hr : r ∣ q) (a : (ZMod q)ˣ) :
    floorError k a = floorError h (ZMod.unitsMap hr a) := by
  have hv : ((ZMod.unitsMap hr a : (ZMod r)ˣ) : ZMod r).val = (a : ZMod q).val % r := by
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [residue_nat, residue_nat, hv, Nat.mul_mod_mod, ← hk]
  generalize (a : ZMod q).val = x
  rw [← hq, Nat.mul_assoc, Nat.mul_mod_mul_left]
  push_cast
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  field_simp

theorem unit_row_coefficient (h : ℕ) (hu : h.Coprime r) (ψ : DirichletCharacter ℂ r) :
    coefficient (floorError h) ψ = ψ h * characterWeight ψ := by
  let u := ((ZMod.isUnit_iff_coprime h r).mpr hu).unit
  have hv : (u : ZMod r) = h := IsUnit.unit_spec _
  have hf : floorError h = fun a : (ZMod r)ˣ => residueWeight (((u * a : (ZMod r)ˣ) : ZMod r)) := by
    funext a
    rw [floorError_eq_residueWeight, Units.val_mul, hv]
  rw [hf]
  simpa only [hv, characterWeight] using
    coefficient_translate (fun a : (ZMod r)ˣ => residueWeight (a : ZMod r)) u ψ

def sectorTerm (r h : ℕ) [NeZero r] (hr : r ∣ q) (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact ∑ ψ : DirichletCharacter ℂ r,
    if ψ.changeLevel hr = χ then ψ h * characterWeight ψ else 0

def reducedTerm (k : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  let g := k.gcd q
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : g ∣ q := Nat.gcd_dvd_right k q
  haveI : NeZero (q/g) := ⟨(Nat.div_pos (Nat.le_of_dvd hq hd) (Nat.gcd_pos_of_pos_right k hq)).ne'⟩
  sectorTerm (q/g) (k/g) (Nat.div_dvd_of_dvd hd) χ

theorem coefficient_row_reduced (k : ℕ) (χ : DirichletCharacter ℂ q) :
    coefficient (floorError k) χ = reducedTerm k χ := by
  classical
  let g := k.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right k (Nat.pos_of_ne_zero (NeZero.ne q))
  have hd : g ∣ q := Nat.gcd_dvd_right k q
  have : NeZero (q/g) := ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hd) hg).ne'⟩
  have hr := Nat.div_dvd_of_dvd hd
  have h := row_reduces (k := k) hg (Nat.mul_div_cancel' hd)
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left k q)) hr
  rw [show floorError (p := q) k = _ from funext h, coefficient_pullback]
  change (∑ ψ : DirichletCharacter ℂ (q/g), if ψ.changeLevel hr = χ then
      coefficient (floorError (k/g)) ψ else 0) = _
  unfold reducedTerm sectorTerm
  apply sum_congr rfl
  intro ψ _
  rw [unit_row_coefficient (k/g) (Nat.coprime_div_gcd_div_gcd hg) ψ]

theorem coefficient_eq_reduced_terms (N : ℕ) (χ : DirichletCharacter ℂ q) :
    coefficient (rankError N) χ =
      ∑ k ∈ Icc 1 N, (mertens (N/k) : ℂ) * reducedTerm k χ := by
  rw [coefficient_eq_mertens_rows]
  simp_rw [coefficient_row_reduced]

theorem jointEnergy_eq_reduced_terms (N : ℕ) :
    jointEnergy q N = ∑ χ : DirichletCharacter ℂ q,
      ‖∑ k ∈ Icc 1 N, (mertens (N/k) : ℂ) * reducedTerm k χ‖ ^ 2 := by
  rw [← all_components_energy]
  simp_rw [coefficient_eq_reduced_terms]

end
end FareyComposite
