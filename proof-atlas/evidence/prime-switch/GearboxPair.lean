import FourierHelix
import OracleAtoms

namespace GearboxPair

open FourierHelix.Oracle

/-- Choose the original shell coordinate by solving its affine equation for `φ₃`. -/
theorem shell_address (k : ℕ) (φ₁ n : ℝ) :
    shell k φ₁ ((k.factorial : ℝ) + φ₁ - n) = n := by
  unfold shell
  ring

/-- The ordered pair of original teeth with evaluated amplitude one. -/
noncomputable def unitPair (N t₁ t₂ s : ℝ) : ℂ × ℂ :=
  (z₁ N t₁ t₂ 1 s, z₂ N t₁ t₂ 1 s)

/-- Feed the factorial-oracle label to the spread input and leave the spin free. -/
noncomputable def readout (n y : ℕ) (t₁ s : ℝ) : ℂ × ℂ :=
  unitPair (n : ℝ) t₁ (OracleAtoms.label n y : ℝ) s

private theorem sourcePhase_mul_shell {a : ℝ} (ha : a ≠ 0) (k m s : ℝ) :
    sourcePhase (a * k) s (a * m) = sourcePhase k s m := by
  simp only [sourcePhase_eq, mul_assoc, mul_div_mul_left _ _ ha]

theorem readout_eq_probe {n : ℕ} (hn : 0 < n) (y : ℕ) (t₁ s : ℝ) :
    readout n y t₁ s = unitPair (FactorSearch.probe n y : ℝ) t₁ 1 s := by
  let a : ℝ := OracleAtoms.label n y
  let m : ℝ := FactorSearch.probe n y
  have hprod : a * m = (n : ℝ) := by
    change (OracleAtoms.label n y : ℝ) * (FactorSearch.probe n y : ℝ) = (n : ℝ)
    exact_mod_cast OracleAtoms.label_mul_probe n y
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : a ≠ 0 := by
    intro ha
    exact hn' (by simpa [ha] using hprod.symm)
  change unitPair (n : ℝ) t₁ a s = unitPair m t₁ 1 s
  rw [← hprod]
  simp only [unitPair, z₁, z₂,
    show a * m * t₁ - a = a * (m * t₁ - 1) by ring,
    show a * m * t₁ + a = a * (m * t₁ + 1) by ring,
    sourcePhase_mul_shell ha]

/-- Equal probes give equal ordered teeth at every real spin with the same carrier. -/
theorem readout_eq_of_probe_eq {n n' y y' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (hprobe : FactorSearch.probe n y = FactorSearch.probe n' y') (t₁ s : ℝ) :
    readout n y t₁ s = readout n' y' t₁ s := by
  rw [readout_eq_probe hn, readout_eq_probe hn', hprobe]

/-- Opposite weights on equal-probe shells cancel on both teeth simultaneously. -/
theorem opposite_probe_terms_cancel {n n' y y' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (hprobe : FactorSearch.probe n y = FactorSearch.probe n' y') (t₁ s : ℝ) (c : ℂ) :
    c • readout n y t₁ s + (-c) • readout n' y' t₁ s = 0 := by
  rw [readout_eq_of_probe_eq hn hn' hprobe t₁ s, neg_smul, add_neg_cancel]

/-- The shells `73 * 101` and `77 * 101` have common probe order `101` at `y = 97`. -/
theorem example_7373_7777 :
    FactorSearch.probe 7373 97 = 101 ∧ FactorSearch.probe 7777 97 = 101 ∧
      ∀ t₁ s, readout 7373 97 t₁ s - readout 7777 97 t₁ s = 0 := by
  have h₁ : FactorSearch.probe 7373 97 = 101 := by decide +kernel
  have h₂ : FactorSearch.probe 7777 97 = 101 := by decide +kernel
  refine ⟨h₁, h₂, fun t₁ s => sub_eq_zero.mpr ?_⟩
  exact readout_eq_of_probe_eq (by decide) (by decide) (h₁.trans h₂.symm) t₁ s

end GearboxPair
