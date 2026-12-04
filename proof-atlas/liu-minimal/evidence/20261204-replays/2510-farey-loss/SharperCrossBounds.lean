import ResidueImbalance

/-! Sharper unconditional bounds and Parseval convolution identities for odd
Dirichlet-character sector pairs at a shared modulus `d = gcd(r, s)`.

Additive formalization for `FVLT_COMPOSITE_FAREY_LOSS_AUDIT_v0_1_20261204`.
Proves all inequalities for arbitrary cutoff `N : ℕ` and arbitrary admissible
sector pairs `(g, h)` with `g * r = q`, `h * s = q`, `r.gcd s = d`. -/

namespace FareyComposite
open Finset
open scoped Classical ComplexConjugate
noncomputable section

section ResidueL2

variable {r d : ℕ} [NeZero d]

/-- Unit-restricted signed Mertens residue mass modulo `d`. -/
def unitResidueMass (Y r : ℕ) {d : ℕ} (b : (ZMod d)ˣ) : ℂ :=
  (residueMass Y r (b : ZMod d) : ℂ)

/-- Squared `ℓ^2` odd-part residue imbalance energy modulo `d`. -/
def oddResidueL2 (Y r d : ℕ) [NeZero d] : ℝ :=
  ∑ b : (ZMod d)ˣ,
    (((residueMass Y r (b : ZMod d) : ℝ) -
      residueMass Y r (((-1 : (ZMod d)ˣ) * b : (ZMod d)ˣ) : ZMod d)) / 2) ^ 2

theorem twist_eq_unit_residueMass (Y : ℕ) (hd : d ∣ r) (ψ : DirichletCharacter ℂ d) :
    twistSum Y 1 (ψ.changeLevel hd) = ∑ b : (ZMod d)ˣ, unitResidueMass Y r b * ψ b := by
  rw [twist_eq_residueMass]
  symm
  have hsub : ∑ b ∈ (univ : Finset (ZMod d)).filter IsUnit, (residueMass Y r b : ℂ) * ψ b =
      ∑ b : ZMod d, (residueMass Y r b : ℂ) * ψ b := by
    apply sum_subset (filter_subset _ _)
    intro b _ hnot
    have hnu : ¬ IsUnit b := fun hu => hnot (mem_filter.mpr ⟨mem_univ _, hu⟩)
    simp [ψ.map_nonunit hnu]
  rw [← hsub]
  refine sum_bij (fun (u : (ZMod d)ˣ) _ => (u : ZMod d))
    (fun u _ => mem_filter.mpr ⟨mem_univ _, u.isUnit⟩)
    (fun _ _ _ _ h => Units.ext h)
    (fun b hb => ⟨(mem_filter.mp hb).2.unit, mem_univ _, IsUnit.unit_spec _⟩)
    (fun u _ => rfl)

theorem twist_eq_phi_mul_conj_coeff (Y : ℕ) (hd : d ∣ r) (ψ : DirichletCharacter ℂ d) :
    twistSum Y 1 (ψ.changeLevel hd) =
      (d.totient : ℂ) * conj (coefficient (unitResidueMass Y r) ψ) := by
  rw [twist_eq_unit_residueMass]
  have ht : (d.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hun : ∀ b : (ZMod d)ˣ, (unitResidueMass Y r b : ℂ) =
      ((residueMass Y r (b : ZMod d) : ℝ) : ℂ) := fun b => by simp [unitResidueMass]
  unfold coefficient
  simp only [map_mul, map_inv₀, map_natCast, map_sum, Complex.conj_conj, ← mul_assoc]
  rw [show (d.totient : ℂ) * (d.totient : ℂ)⁻¹ = 1 from mul_inv_cancel₀ ht, one_mul]
  apply sum_congr rfl
  intro b _
  rw [hun b, Complex.conj_ofReal]

theorem odd_twist_energy_eq_residue_l2 (Y : ℕ) (hd : d ∣ r) :
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
      ‖twistSum Y 1 (ψ.changeLevel hd)‖ ^ 2 = (d.totient : ℝ) * oddResidueL2 Y r d := by
  let g : (ZMod d)ˣ → ℂ := oddPart (unitResidueMass Y r)
  have hnorm (ψ : DirichletCharacter ℂ d) :
      (if ψ.Odd then ‖twistSum Y 1 (ψ.changeLevel hd)‖ ^ 2 else 0) =
        (d.totient : ℝ) ^ 2 * ‖coefficient g ψ‖ ^ 2 := by
    rw [coefficient_oddPart]
    split_ifs with ho
    · rw [twist_eq_phi_mul_conj_coeff, norm_mul, Complex.norm_conj, Complex.norm_natCast, mul_pow]
    · simp
  have hodd (b : (ZMod d)ˣ) : ‖g b‖ ^ 2 =
      (((residueMass Y r (b : ZMod d) : ℝ) -
        residueMass Y r (((-1 : (ZMod d)ˣ) * b : (ZMod d)ˣ) : ZMod d)) / 2) ^ 2 := by
    let t : ℝ := ((residueMass Y r (b : ZMod d) : ℝ) -
      residueMass Y r (((-1 : (ZMod d)ˣ) * b : (ZMod d)ˣ) : ZMod d)) / 2
    have hb : g b = (t : ℂ) := by
      simp [g, oddPart, unitResidueMass, t]
    rw [hb, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have ht : (d.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  calc
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
        ‖twistSum Y 1 (ψ.changeLevel hd)‖ ^ 2
      = ∑ ψ : DirichletCharacter ℂ d,
          if ψ.Odd then ‖twistSum Y 1 (ψ.changeLevel hd)‖ ^ 2 else 0 := by
            rw [sum_filter]
    _ = (d.totient : ℝ) ^ 2 * ∑ ψ : DirichletCharacter ℂ d, ‖coefficient g ψ‖ ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl (fun ψ _ => hnorm ψ)
    _ = (d.totient : ℝ) ^ 2 * ((d.totient : ℝ)⁻¹ * ∑ b : (ZMod d)ˣ, ‖g b‖ ^ 2) := by
          rw [parseval]
    _ = (d.totient : ℝ) * oddResidueL2 Y r d := by
          unfold oddResidueL2
          simp_rw [hodd]
          field_simp [ht]

end ResidueL2

section MultiplicativeConvolutions

variable {d : ℕ} [NeZero d]

/-- Correlation-type multiplicative convolution on `(ZMod d)ˣ`:
`(mulConv f₁ f₂) a = ∑ c, f₁ (a * c) * f₂ c`. -/
def mulConv (f₁ f₂ : (ZMod d)ˣ → ℂ) (a : (ZMod d)ˣ) : ℂ :=
  ∑ c : (ZMod d)ˣ, f₁ (a * c) * f₂ c

theorem coefficient_mulConv (f₁ f₂ : (ZMod d)ˣ → ℂ) (ψ : DirichletCharacter ℂ d) :
    coefficient (mulConv f₁ f₂) ψ =
      coefficient f₁ ψ * ∑ c : (ZMod d)ˣ, f₂ c * ψ c := by
  have hunit (c a : (ZMod d)ˣ) : ψ c * conj (ψ (a * c : (ZMod d)ˣ)) = conj (ψ a) := by
    have hc : ψ c * conj (ψ c) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, ψ.unit_norm_eq_one]
      norm_num
    calc
      ψ c * conj (ψ (a * c : (ZMod d)ˣ))
        = ψ c * (conj (ψ a) * conj (ψ c)) := by rw [Units.val_mul, map_mul, map_mul]
      _ = (ψ c * conj (ψ c)) * conj (ψ a) := by ring
      _ = conj (ψ a) := by rw [hc, one_mul]
  unfold coefficient mulConv
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    (d.totient : ℂ)⁻¹ * ∑ c : (ZMod d)ˣ, ∑ a : (ZMod d)ˣ, (f₁ (a * c) * f₂ c) * conj (ψ a)
      = (d.totient : ℂ)⁻¹ * ∑ c : (ZMod d)ˣ,
          (f₂ c * ψ c) * ∑ a : (ZMod d)ˣ, f₁ a * conj (ψ a) := by
          congr 1
          apply sum_congr rfl
          intro c _
          rw [mul_sum]
          refine Fintype.sum_equiv (Equiv.mulRight c)
            (fun a => (f₁ (a * c) * f₂ c) * conj (ψ a))
            (fun u => (f₂ c * ψ c) * (f₁ u * conj (ψ u))) (fun a => ?_)
          change (f₁ (a * c) * f₂ c) * conj (ψ a) =
            (f₂ c * ψ c) * (f₁ (a * c) * conj (ψ (a * c : (ZMod d)ˣ)))
          calc
            (f₁ (a * c) * f₂ c) * conj (ψ a)
              = (f₁ (a * c) * f₂ c) * (ψ c * conj (ψ (a * c : (ZMod d)ˣ))) := by rw [hunit c a]
            _ = (f₂ c * ψ c) * (f₁ (a * c) * conj (ψ (a * c : (ZMod d)ˣ))) := by ring
    _ = ((d.totient : ℂ)⁻¹ * ∑ a : (ZMod d)ˣ, f₁ a * conj (ψ a)) *
          ∑ c : (ZMod d)ˣ, f₂ c * ψ c := by
          rw [← sum_mul]
          ring

/-- Standard multiplicative Dirichlet convolution on `(ZMod d)ˣ`:
`(dirConv f₁ f₂) w = ∑ u, f₁ u * f₂ (w * u⁻¹)`. -/
def dirConv (f₁ f₂ : (ZMod d)ˣ → ℂ) (w : (ZMod d)ˣ) : ℂ :=
  ∑ u : (ZMod d)ˣ, f₁ u * f₂ (w * u⁻¹)

theorem coefficient_dirConv (f₁ f₂ : (ZMod d)ˣ → ℂ) (ψ : DirichletCharacter ℂ d) :
    coefficient (dirConv f₁ f₂) ψ =
      (d.totient : ℂ) * coefficient f₁ ψ * coefficient f₂ ψ := by
  have ht : (d.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hsum : ∑ w : (ZMod d)ˣ, dirConv f₁ f₂ w * conj (ψ w) =
      (∑ u : (ZMod d)ˣ, f₁ u * conj (ψ u)) * ∑ v : (ZMod d)ˣ, f₂ v * conj (ψ v) := by
    unfold dirConv
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulRight u)
      (fun v => (f₁ u * conj (ψ u)) * (f₂ v * conj (ψ v)))
      (fun w => (f₁ u * f₂ (w * u⁻¹)) * conj (ψ w)) (fun v => ?_)).symm
    have hconj : conj (ψ (v * u : (ZMod d)ˣ)) = conj (ψ u) * conj (ψ v) := by
      rw [Units.val_mul, map_mul, map_mul]
      ring
    change (f₁ u * conj (ψ u)) * (f₂ v * conj (ψ v)) =
      (f₁ u * f₂ ((v * u) * u⁻¹)) * conj (ψ (v * u : (ZMod d)ˣ))
    rw [mul_inv_cancel_right, hconj]
    ring
  unfold coefficient
  rw [hsum]
  field_simp [ht]

end MultiplicativeConvolutions

section SignAndPhaseLosses

/-- Discarding relative signs across odd shared characters bounds `|C|` by `L1_sign`. -/
theorem odd_cross_abs_le_sum_abs_cross {q r s d : ℕ} [NeZero q] [NeZero r] [NeZero s] [NeZero d]
    (N g h : ℕ) (hg : 0 < g) (hh : 0 < h) (hr : g * r = q) (hs : h * s = q)
    (hd : r.gcd s = d) :
    |∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
        crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)| ≤
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
        |crossEnergy (twistAmplitude (N / g) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_left r s)))
          (twistAmplitude (N / h) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_right r s)))| := by
  rw [sector_cross_eq_common_twists N g h hg hh hr hs hd]
  exact abs_sum_le_sum_abs _ _

/-- Discarding both relative signs and per-character complex phases bounds `|C|` by `L1_phase`. -/
theorem odd_cross_abs_le_sum_amp {q r s d : ℕ} [NeZero q] [NeZero r] [NeZero s] [NeZero d]
    (N g h : ℕ) (hg : 0 < g) (hh : 0 < h) (hr : g * r = q) (hs : h * s = q)
    (hd : r.gcd s = d) :
    |∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
        crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)| ≤
      2 * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
        ‖twistAmplitude (N / g) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_left r s))‖ *
          ‖twistAmplitude (N / h) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_right r s))‖ := by
  have step (ψ : DirichletCharacter ℂ d) :
      |crossEnergy (twistAmplitude (N / g) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_left r s)))
        (twistAmplitude (N / h) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_right r s)))| ≤
      2 * (‖twistAmplitude (N / g) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_left r s))‖ *
        ‖twistAmplitude (N / h) (ψ.changeLevel (hd ▸ Nat.gcd_dvd_right r s))‖) := by
    rw [crossEnergy_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  rw [mul_sum]
  exact (odd_cross_abs_le_sum_abs_cross N g h hg hh hr hs hd).trans
    (sum_le_sum (fun ψ _ => step ψ))

end SignAndPhaseLosses

section SharedFibreEnergyBound

/-- Shared-modulus odd character energy for one deflated sector:
`∑_{ψ odd mod d} ‖twistAmplitude Y (ψ.changeLevel hd)‖^2`. -/
def sharedSectorEnergy {r d : ℕ} [NeZero r] [NeZero d] (Y : ℕ) (hd : d ∣ r) : ℝ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
    ‖twistAmplitude Y (ψ.changeLevel hd)‖ ^ 2

/-- **Sharper Inequality 1 (`L2_ampCS`)**: Keep each odd character's actual
Mertens twist paired with its own residue weight before applying Cauchy–Schwarz. -/
theorem cross_sq_le_shared_fibre_energy {q r s d : ℕ} [NeZero q] [NeZero r] [NeZero s] [NeZero d]
    (N g h : ℕ) (hg : 0 < g) (hh : 0 < h) (hr : g * r = q) (hs : h * s = q)
    (hd : r.gcd s = d) (dr : d ∣ r) (ds : d ∣ s) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)) ^ 2 ≤
    4 * sharedSectorEnergy (N / g) dr * sharedSectorEnergy (N / h) ds := by
  have h1 : |∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)| ≤
      2 * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
        ‖twistAmplitude (N / g) (ψ.changeLevel dr)‖ *
          ‖twistAmplitude (N / h) (ψ.changeLevel ds)‖ := by
    simpa only using odd_cross_abs_le_sum_amp N g h hg hh hr hs hd
  calc
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
        crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)) ^ 2
      = |∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
          crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
          ‖twistAmplitude (N / g) (ψ.changeLevel dr)‖ *
            ‖twistAmplitude (N / h) (ψ.changeLevel ds)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = 4 * (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
          ‖twistAmplitude (N / g) (ψ.changeLevel dr)‖ *
            ‖twistAmplitude (N / h) (ψ.changeLevel ds)‖) ^ 2 := by ring
    _ ≤ 4 * (sharedSectorEnergy (N / g) dr * sharedSectorEnergy (N / h) ds) := by
        unfold sharedSectorEnergy
        exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq ..) (by norm_num)
    _ = 4 * sharedSectorEnergy (N / g) dr * sharedSectorEnergy (N / h) ds := by ring

/-- Exact character-free Parseval evaluation of `sharedSectorEnergy` as the
squared `ℓ^2` norm of the multiplicative convolution of the odd residue-moment
profile and the odd Mertens residue mass modulo `d`. -/
theorem sharedSectorEnergy_eq_fibre_conv {r d : ℕ} [NeZero r] [NeZero d]
    (Y : ℕ) (hd : d ∣ r) :
    sharedSectorEnergy Y hd =
      (fibreScale hd) ^ 2 / (d.totient : ℝ) * ∑ a : (ZMod d)ˣ,
        ‖mulConv (oddPart (fun b => (fibreMoment hd b : ℂ)))
          (oddPart (unitResidueMass Y r)) a‖ ^ 2 := by
  let f₁ := oddPart (fun b : (ZMod d)ˣ => (fibreMoment hd b : ℂ))
  let f₂ : (ZMod d)ˣ → ℂ := oddPart (unitResidueMass Y r)
  have htw (ψ : DirichletCharacter ℂ d) (ho : ψ.Odd) :
      ∑ c : (ZMod d)ˣ, f₂ c * ψ c = twistSum Y 1 (ψ.changeLevel hd) := by
    rw [twist_eq_unit_residueMass]
    have hneg : (∑ c : (ZMod d)ˣ, unitResidueMass Y r ((-1 : (ZMod d)ˣ) * c) * ψ c) =
        -(∑ c : (ZMod d)ˣ, unitResidueMass Y r c * ψ c) := by
      rw [← sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod d)ˣ))
        (fun c => unitResidueMass Y r ((-1 : (ZMod d)ˣ) * c) * ψ c)
        (fun c => -(unitResidueMass Y r c * ψ c)) (fun c => ?_)
      have hm : ψ (((-1 : (ZMod d)ˣ) * c : (ZMod d)ˣ)) = -ψ c := by
        rw [Units.val_mul, map_mul, show ((-1 : (ZMod d)ˣ) : ZMod d) = -1 from rfl,
          show ψ (-1) = -1 from ho]
        ring
      change unitResidueMass Y r ((-1 : (ZMod d)ˣ) * c) * ψ c =
        -(unitResidueMass Y r ((-1 : (ZMod d)ˣ) * c) * ψ ((-1 : (ZMod d)ˣ) * c))
      rw [← Units.val_mul, hm]
      ring
    have hsum : ∑ c : (ZMod d)ˣ, f₂ c * ψ c =
        ((∑ c : (ZMod d)ˣ, unitResidueMass Y r c * ψ c) -
          ∑ c : (ZMod d)ˣ, unitResidueMass Y r ((-1 : (ZMod d)ˣ) * c) * ψ c) / 2 := by
      change ∑ c : (ZMod d)ˣ,
          ((unitResidueMass Y r c - unitResidueMass Y r ((-1 : (ZMod d)ˣ) * c)) / 2) * ψ c = _
      simp only [div_eq_mul_inv, sub_mul, sum_sub_distrib]
      simp_rw [show ∀ x y : ℂ, x * 2⁻¹ * y = x * y * 2⁻¹ by intros; ring, ← sum_mul]
    rw [hsum, hneg]
    ring
  have hamp (ψ : DirichletCharacter ℂ d) :
      (if ψ.Odd then ‖twistAmplitude Y (ψ.changeLevel hd)‖ ^ 2 else 0) =
        (fibreScale hd) ^ 2 * ‖coefficient (mulConv f₁ f₂) ψ‖ ^ 2 := by
    rw [coefficient_mulConv, coefficient_oddPart]
    split_ifs with ho
    · have h1 : twistAmplitude Y (ψ.changeLevel hd) =
          (fibreScale hd : ℂ) *
            (coefficient (fun b => (fibreMoment hd b : ℂ)) ψ * ∑ c : (ZMod d)ˣ, f₂ c * ψ c) := by
        rw [twistAmplitude, weight_eq_scaled_coefficient, htw ψ ho]
        ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    · simp
  calc
    sharedSectorEnergy Y hd
      = ∑ ψ : DirichletCharacter ℂ d,
          if ψ.Odd then ‖twistAmplitude Y (ψ.changeLevel hd)‖ ^ 2 else 0 := by
            unfold sharedSectorEnergy
            rw [sum_filter]
    _ = (fibreScale hd) ^ 2 * ∑ ψ : DirichletCharacter ℂ d, ‖coefficient (mulConv f₁ f₂) ψ‖ ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl (fun ψ _ => hamp ψ)
    _ = (fibreScale hd) ^ 2 / (d.totient : ℝ) * ∑ a : (ZMod d)ˣ, ‖mulConv f₁ f₂ a‖ ^ 2 := by
          rw [parseval, div_eq_mul_inv, mul_assoc]

/-- The shared-fibre energy bound dominates every common twist upper bound `U, V`. -/
theorem shared_fibre_bound_le_common_twist {r s d : ℕ} [NeZero r] [NeZero s] [NeZero d]
    (N g h : ℕ) (dr : d ∣ r) (ds : d ∣ s) {U V : ℝ}
    (hx : ∀ ψ : DirichletCharacter ℂ d, ψ.Odd → ‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ ≤ U)
    (hy : ∀ ψ : DirichletCharacter ℂ d, ψ.Odd → ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖ ≤ V) :
    4 * sharedSectorEnergy (N / g) dr * sharedSectorEnergy (N / h) ds ≤
      (2 * U * V) ^ 2 * (momentEnergy dr * momentEnergy ds) := by
  have single {v : ℕ} [NeZero v] (Y : ℕ) (dv : d ∣ v) {M : ℝ}
      (hm : ∀ ψ : DirichletCharacter ℂ d, ψ.Odd → ‖twistSum Y 1 (ψ.changeLevel dv)‖ ≤ M) :
      sharedSectorEnergy Y dv ≤ M ^ 2 * momentEnergy dv := by
    unfold sharedSectorEnergy momentEnergy
    rw [← odd_weight_energy dv, mul_sum]
    apply sum_le_sum
    intro ψ hψ
    rw [twistAmplitude, norm_mul, mul_pow, mul_comm (M ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hm ψ (mem_filter.mp hψ).2) 2)
      (sq_nonneg _)
  have h1 := single (N / g) dr hx
  have h2 := single (N / h) ds hy
  have hs1 : 0 ≤ sharedSectorEnergy (N / g) dr := by
    unfold sharedSectorEnergy
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have hm1 : 0 ≤ U ^ 2 * momentEnergy dr := by
    unfold momentEnergy
    rw [← odd_weight_energy dr]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    4 * sharedSectorEnergy (N / g) dr * sharedSectorEnergy (N / h) ds
      = 4 * (sharedSectorEnergy (N / g) dr * sharedSectorEnergy (N / h) ds) := by ring
    _ ≤ 4 * ((U ^ 2 * momentEnergy dr) * (V ^ 2 * momentEnergy ds)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (sum_nonneg (fun _ _ => sq_nonneg _)) hm1)
          (by norm_num)
    _ = (2 * U * V) ^ 2 * (momentEnergy dr * momentEnergy ds) := by ring

/-- Pointwise dominance over the existing `cross_sq_le_imbalance` bound for every cutoff and pair. -/
theorem shared_fibre_bound_le_imbalance {r s d : ℕ} [NeZero r] [NeZero s] [NeZero d]
    (N g h : ℕ) (dr : d ∣ r) (ds : d ∣ s) :
    4 * sharedSectorEnergy (N / g) dr * sharedSectorEnergy (N / h) ds ≤
      (2 * imbalance (N / g) r d * imbalance (N / h) s d) ^ 2 *
        (momentEnergy dr * momentEnergy ds) :=
  shared_fibre_bound_le_common_twist N g h dr ds
    (odd_twist_le_imbalance (N / g) dr)
    (odd_twist_le_imbalance (N / h) ds)

/-- The shared-modulus odd energy is bounded above by the full odd diagonal energy of that sector. -/
theorem sharedSectorEnergy_le_odd_sector_energy {q r d : ℕ} [NeZero q] [NeZero r] [NeZero d]
    (N g : ℕ) (hg : 0 < g) (hr : g * r = q) (dr : d ∣ r) :
    sharedSectorEnergy (N / g) dr ≤
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
        ‖sectorAmplitude N g χ‖ ^ 2 := by
  have rq : r ∣ q := hr ▸ dvd_mul_left r g
  have dq : d ∣ q := dr.trans rq
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd
  let T := (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd
  let lift := DirichletCharacter.changeLevel (R := ℂ) dq
  have hi := DirichletCharacter.changeLevel_injective (R := ℂ) dq
  have hterm : sharedSectorEnergy (N / g) dr =
      ∑ χ ∈ S.image lift, ‖sectorAmplitude N g χ‖ ^ 2 := by
    rw [sum_image (fun _ _ _ _ h => hi h)]
    unfold sharedSectorEnergy
    apply sum_congr rfl
    intro ψ _
    change ‖twistAmplitude (N / g) (ψ.changeLevel dr)‖ ^ 2 =
      ‖sectorAmplitude N g (ψ.changeLevel dq)‖ ^ 2
    rw [← lifted_sector N g hg hr rq (ψ.changeLevel dr),
      DirichletCharacter.changeLevel_trans ψ dr rq]
  rw [hterm]
  apply sum_le_sum_of_subset_of_nonneg
  · intro χ hχ
    obtain ⟨ψ, hψ, rfl⟩ := mem_image.mp hχ
    exact mem_filter.mpr ⟨mem_univ _, (odd_changeLevel_iff dq ψ).2 (mem_filter.mp hψ).2⟩
  · intro χ _ _
    exact sq_nonneg _

end SharedFibreEnergyBound

section DecoupledConvolutionBound

/-- Coupled static residue-weight energy: `∑_{ψ odd mod d} ‖A(ψ)‖^2 * ‖B(ψ)‖^2`. -/
def coupledWeightEnergy {r s d : ℕ} [NeZero r] [NeZero s] [NeZero d]
    (dr : d ∣ r) (ds : d ∣ s) : ℝ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
    ‖characterWeight (ψ.changeLevel dr)‖ ^ 2 * ‖characterWeight (ψ.changeLevel ds)‖ ^ 2

/-- Coupled odd Mertens twist energy: `∑_{ψ odd mod d} ‖x(ψ)‖^2 * ‖y(ψ)‖^2`. -/
def coupledTwistEnergy {r s d : ℕ} [NeZero r] [NeZero s] [NeZero d]
    (Y₁ Y₂ : ℕ) (dr : d ∣ r) (ds : d ∣ s) : ℝ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
    ‖twistSum Y₁ 1 (ψ.changeLevel dr)‖ ^ 2 * ‖twistSum Y₂ 1 (ψ.changeLevel ds)‖ ^ 2

/-- **Sharper Inequality 2 (`S3_prodCS`)**: Decouple static residue weights from
dynamic Mertens twists while keeping their paired character products intact. -/
theorem cross_sq_le_coupled_conv_energy {q r s d : ℕ} [NeZero q] [NeZero r] [NeZero s] [NeZero d]
    (N g h : ℕ) (hg : 0 < g) (hh : 0 < h) (hr : g * r = q) (hs : h * s = q)
    (hd : r.gcd s = d) (dr : d ∣ r) (ds : d ∣ s) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)) ^ 2 ≤
    4 * coupledWeightEnergy dr ds * coupledTwistEnergy (N / g) (N / h) dr ds := by
  have h1 : |∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)| ≤
      2 * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
        (‖characterWeight (ψ.changeLevel dr)‖ * ‖characterWeight (ψ.changeLevel ds)‖) *
          (‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ * ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖) := by
    have hamp := odd_cross_abs_le_sum_amp N g h hg hh hr hs hd
    refine hamp.trans_eq ?_
    congr 1
    apply sum_congr rfl
    intro ψ _
    simp only [twistAmplitude, norm_mul]
    ring
  calc
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
        crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)) ^ 2
      = |∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
          crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
          (‖characterWeight (ψ.changeLevel dr)‖ * ‖characterWeight (ψ.changeLevel ds)‖) *
            (‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ * ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = 4 * (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
          (‖characterWeight (ψ.changeLevel dr)‖ * ‖characterWeight (ψ.changeLevel ds)‖) *
            (‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ * ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖)) ^ 2 := by
        ring
    _ ≤ 4 * (coupledWeightEnergy dr ds * coupledTwistEnergy (N / g) (N / h) dr ds) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hcs := sum_mul_sq_le_sq_mul_sq
          ((univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd)
          (fun ψ => ‖characterWeight (ψ.changeLevel dr)‖ * ‖characterWeight (ψ.changeLevel ds)‖)
          (fun ψ => ‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ * ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖)
        refine hcs.trans_eq ?_
        unfold coupledWeightEnergy coupledTwistEnergy
        simp_rw [mul_pow]
    _ = 4 * coupledWeightEnergy dr ds * coupledTwistEnergy (N / g) (N / h) dr ds := by ring

/-- Exact character-free Parseval evaluation of `coupledWeightEnergy` via `dirConv`
of the two integer odd fibre-moment profiles. -/
theorem coupledWeightEnergy_eq_conv {r s d : ℕ} [NeZero r] [NeZero s] [NeZero d]
    (dr : d ∣ r) (ds : d ∣ s) :
    coupledWeightEnergy dr ds =
      (fibreScale dr) ^ 2 * (fibreScale ds) ^ 2 / (d.totient : ℝ) ^ 3 * ∑ w : (ZMod d)ˣ,
        ‖dirConv (oddPart (fun b => (fibreMoment dr b : ℂ)))
          (oddPart (fun b => (fibreMoment ds b : ℂ))) w‖ ^ 2 := by
  let f₁ := oddPart (fun b : (ZMod d)ˣ => (fibreMoment dr b : ℂ))
  let f₂ := oddPart (fun b : (ZMod d)ˣ => (fibreMoment ds b : ℂ))
  have ht : (d.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hterm (ψ : DirichletCharacter ℂ d) :
      (if ψ.Odd then ‖characterWeight (ψ.changeLevel dr)‖ ^ 2 *
          ‖characterWeight (ψ.changeLevel ds)‖ ^ 2 else 0) =
        ((fibreScale dr * fibreScale ds) / (d.totient : ℝ)) ^ 2 *
          ‖coefficient (dirConv f₁ f₂) ψ‖ ^ 2 := by
    rw [coefficient_dirConv, coefficient_oddPart, coefficient_oddPart]
    split_ifs with ho
    · have h1 : characterWeight (ψ.changeLevel dr) * characterWeight (ψ.changeLevel ds) =
          (((fibreScale dr * fibreScale ds) / (d.totient : ℝ) : ℝ) : ℂ) *
            ((d.totient : ℂ) * coefficient (fun b => (fibreMoment dr b : ℂ)) ψ *
              coefficient (fun b => (fibreMoment ds b : ℂ)) ψ) := by
        rw [weight_eq_scaled_coefficient, weight_eq_scaled_coefficient]
        have htc : (d.totient : ℂ) ≠ 0 := by exact_mod_cast ht
        push_cast
        field_simp [htc]
      have hn : ‖characterWeight (ψ.changeLevel dr)‖ ^ 2 *
          ‖characterWeight (ψ.changeLevel ds)‖ ^ 2 =
          ‖characterWeight (ψ.changeLevel dr) * characterWeight (ψ.changeLevel ds)‖ ^ 2 := by
        rw [norm_mul, mul_pow]
      rw [hn, h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  calc
    coupledWeightEnergy dr ds
      = ∑ ψ : DirichletCharacter ℂ d,
          if ψ.Odd then ‖characterWeight (ψ.changeLevel dr)‖ ^ 2 *
            ‖characterWeight (ψ.changeLevel ds)‖ ^ 2 else 0 := by
            unfold coupledWeightEnergy
            rw [sum_filter]
    _ = ((fibreScale dr * fibreScale ds) / (d.totient : ℝ)) ^ 2 *
          ∑ ψ : DirichletCharacter ℂ d, ‖coefficient (dirConv f₁ f₂) ψ‖ ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl (fun ψ _ => hterm ψ)
    _ = ((fibreScale dr * fibreScale ds) / (d.totient : ℝ)) ^ 2 *
          ((d.totient : ℝ)⁻¹ * ∑ w : (ZMod d)ˣ, ‖dirConv f₁ f₂ w‖ ^ 2) := by
          rw [parseval]
    _ = (fibreScale dr) ^ 2 * (fibreScale ds) ^ 2 / (d.totient : ℝ) ^ 3 *
          ∑ w : (ZMod d)ˣ, ‖dirConv f₁ f₂ w‖ ^ 2 := by
          field_simp [ht]

/-- Exact character-free Parseval evaluation of `coupledTwistEnergy` via `dirConv`
of the two odd Mertens residue-mass vectors. -/
theorem coupledTwistEnergy_eq_conv {r s d : ℕ} [NeZero r] [NeZero s] [NeZero d]
    (Y₁ Y₂ : ℕ) (dr : d ∣ r) (ds : d ∣ s) :
    coupledTwistEnergy Y₁ Y₂ dr ds =
      (d.totient : ℝ) * ∑ w : (ZMod d)ˣ,
        ‖dirConv (oddPart (unitResidueMass Y₁ r)) (oddPart (unitResidueMass Y₂ s)) w‖ ^ 2 := by
  let g₁ : (ZMod d)ˣ → ℂ := oddPart (unitResidueMass Y₁ r)
  let g₂ : (ZMod d)ˣ → ℂ := oddPart (unitResidueMass Y₂ s)
  have ht : (d.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hodd_norm {v : ℕ} [NeZero v] (Y : ℕ) (dv : d ∣ v) (ψ : DirichletCharacter ℂ d)
      (ho : ψ.Odd) :
      ‖twistSum Y 1 (ψ.changeLevel dv)‖ =
        (d.totient : ℝ) * ‖coefficient (oddPart (unitResidueMass Y v)) ψ‖ := by
    simp only [coefficient_oddPart, ho, ite_true, twist_eq_phi_mul_conj_coeff, norm_mul,
      Complex.norm_conj, Complex.norm_natCast]
  have hterm (ψ : DirichletCharacter ℂ d) :
      (if ψ.Odd then ‖twistSum Y₁ 1 (ψ.changeLevel dr)‖ ^ 2 *
          ‖twistSum Y₂ 1 (ψ.changeLevel ds)‖ ^ 2 else 0) =
        (d.totient : ℝ) ^ 2 * ‖coefficient (dirConv g₁ g₂) ψ‖ ^ 2 := by
    split_ifs with ho
    · have hc : ‖coefficient (dirConv g₁ g₂) ψ‖ =
          (d.totient : ℝ) * ‖coefficient g₁ ψ‖ * ‖coefficient g₂ ψ‖ := by
        rw [coefficient_dirConv, norm_mul, norm_mul, Complex.norm_natCast]
      rw [hc, hodd_norm Y₁ dr ψ ho, hodd_norm Y₂ ds ψ ho]
      ring
    · have h0 : coefficient g₁ ψ = 0 := by
        dsimp [g₁]
        simp only [coefficient_oddPart, ho, ite_false]
      simp [coefficient_dirConv, h0]
  calc
    coupledTwistEnergy Y₁ Y₂ dr ds
      = ∑ ψ : DirichletCharacter ℂ d,
          if ψ.Odd then ‖twistSum Y₁ 1 (ψ.changeLevel dr)‖ ^ 2 *
            ‖twistSum Y₂ 1 (ψ.changeLevel ds)‖ ^ 2 else 0 := by
            unfold coupledTwistEnergy
            rw [sum_filter]
    _ = (d.totient : ℝ) ^ 2 * ∑ ψ : DirichletCharacter ℂ d, ‖coefficient (dirConv g₁ g₂) ψ‖ ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl (fun ψ _ => hterm ψ)
    _ = (d.totient : ℝ) ^ 2 * ((d.totient : ℝ)⁻¹ * ∑ w : (ZMod d)ˣ, ‖dirConv g₁ g₂ w‖ ^ 2) := by
          rw [parseval]
    _ = (d.totient : ℝ) * ∑ w : (ZMod d)ˣ, ‖dirConv g₁ g₂ w‖ ^ 2 := by
          field_simp [ht]

end DecoupledConvolutionBound

section DualSupWeightL2Twist

/-- **Sharper Inequality 3 (`S1_exactW_L2T`)**: Bound the static character weight product
uniformly by `W`, then apply Cauchy–Schwarz and exact Parseval to the odd Mertens twists
so that all twist energy enters via the `ℓ^2` residue norm (`oddResidueL2`) rather than `ℓ^1`. -/
theorem cross_sq_le_weight_sup_l2_twist {q r s d : ℕ} [NeZero q] [NeZero r] [NeZero s] [NeZero d]
    (N g h : ℕ) (hg : 0 < g) (hh : 0 < h) (hr : g * r = q) (hs : h * s = q)
    (hd : r.gcd s = d) (dr : d ∣ r) (ds : d ∣ s) {W : ℝ} (_hw0 : 0 ≤ W)
    (hw : ∀ ψ : DirichletCharacter ℂ d, ψ.Odd →
      ‖characterWeight (ψ.changeLevel dr) * characterWeight (ψ.changeLevel ds)‖ ≤ W) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)) ^ 2 ≤
    4 * W ^ 2 * (d.totient : ℝ) ^ 2 *
      (oddResidueL2 (N / g) r d * oddResidueL2 (N / h) s d) := by
  have h1 : |∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)| ≤
      2 * W * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
        ‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ * ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖ := by
    have hamp : |∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
        crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)| ≤
        2 * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
          ‖twistAmplitude (N / g) (ψ.changeLevel dr)‖ *
            ‖twistAmplitude (N / h) (ψ.changeLevel ds)‖ := by
      simpa only using odd_cross_abs_le_sum_amp N g h hg hh hr hs hd
    refine hamp.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_sum]
    apply sum_le_sum
    intro ψ hψ
    have ho := (mem_filter.mp hψ).2
    have hwb : ‖characterWeight (ψ.changeLevel dr)‖ * ‖characterWeight (ψ.changeLevel ds)‖ ≤ W := by
      simpa only [norm_mul] using hw ψ ho
    have hprod : 0 ≤ ‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ *
        ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖ := by positivity
    calc
      ‖twistAmplitude (N / g) (ψ.changeLevel dr)‖ *
          ‖twistAmplitude (N / h) (ψ.changeLevel ds)‖
        = (‖characterWeight (ψ.changeLevel dr)‖ * ‖characterWeight (ψ.changeLevel ds)‖) *
            (‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ *
              ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖) := by
            simp only [twistAmplitude, norm_mul]
            ring
      _ ≤ W * (‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ *
            ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖) :=
            mul_le_mul_of_nonneg_right hwb hprod
  calc
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
        crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)) ^ 2
      = |∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
          crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * W * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
          ‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ * ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = 4 * W ^ 2 * (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
          ‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ * ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖) ^ 2 := by
        ring
    _ ≤ 4 * W ^ 2 *
          ((∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
              ‖twistSum (N / g) 1 (ψ.changeLevel dr)‖ ^ 2) *
           ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.Odd,
              ‖twistSum (N / h) 1 (ψ.changeLevel ds)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq ..) (by positivity)
    _ = 4 * W ^ 2 * (((d.totient : ℝ) * oddResidueL2 (N / g) r d) *
          ((d.totient : ℝ) * oddResidueL2 (N / h) s d)) := by
        rw [odd_twist_energy_eq_residue_l2 (N / g) dr,
          odd_twist_energy_eq_residue_l2 (N / h) ds]
    _ = 4 * W ^ 2 * (d.totient : ℝ) ^ 2 *
          (oddResidueL2 (N / g) r d * oddResidueL2 (N / h) s d) := by ring

end DualSupWeightL2Twist

section CombinedBound

/-- Combined unconditional pointwise minimum of `L2_ampCS` and `S3_prodCS`,
proved strictly sharper than (always at most) `cross_sq_le_imbalance`. -/
theorem cross_sq_le_min_sharper_bounds {q r s d : ℕ} [NeZero q] [NeZero r] [NeZero s] [NeZero d]
    (N g h : ℕ) (hg : 0 < g) (hh : 0 < h) (hr : g * r = q) (hs : h * s = q)
    (hd : r.gcd s = d) (dr : d ∣ r) (ds : d ∣ s) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      crossEnergy (sectorAmplitude N g χ) (sectorAmplitude N h χ)) ^ 2 ≤
      min (4 * sharedSectorEnergy (N / g) dr * sharedSectorEnergy (N / h) ds)
        (4 * coupledWeightEnergy dr ds * coupledTwistEnergy (N / g) (N / h) dr ds) ∧
    min (4 * sharedSectorEnergy (N / g) dr * sharedSectorEnergy (N / h) ds)
        (4 * coupledWeightEnergy dr ds * coupledTwistEnergy (N / g) (N / h) dr ds) ≤
      (2 * imbalance (N / g) r d * imbalance (N / h) s d) ^ 2 *
        (momentEnergy dr * momentEnergy ds) := by
  refine ⟨le_min ?_ ?_, ?_⟩
  · exact cross_sq_le_shared_fibre_energy N g h hg hh hr hs hd dr ds
  · exact cross_sq_le_coupled_conv_energy N g h hg hh hr hs hd dr ds
  · exact min_le_of_left_le (shared_fibre_bound_le_imbalance N g h dr ds)

end CombinedBound

end
end FareyComposite
