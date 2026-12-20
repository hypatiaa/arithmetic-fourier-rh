import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

namespace FVLT.FockCheck
noncomputable section
open Finset MvPolynomial

/-- Positive representatives of the conjugate pairs in the historical 720-shell proposal. -/
def paired : Finset (Fin 720) :=
  univ.filter (fun k => 1 ≤ k.val ∧ k.val ≤ 360 ∧ k.val.Coprime 720)

abbrev Mode := {k : Fin 720 // k ∈ paired}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem paired_count : paired.card = 96 := by decide

theorem one_is_paired : (1 : Fin 720) ∈ paired := mem_filter.mpr ⟨mem_univ _, by decide⟩

theorem even_sumset_obstruction {N j k : ℕ} (hN : 2 ∣ N)
    (hj : j.Coprime N) (hk : k.Coprime N) : ¬(j+k).Coprime N := by
  have odd_of {i : ℕ} (hi : i.Coprime N) : ¬2 ∣ i := by
    intro hd
    have h := Nat.dvd_gcd hd hN
    rw [hi.gcd_eq_one] at h
    omega
  have oj := odd_of hj
  have ok := odd_of hk
  intro hs
  have os := odd_of hs
  omega

/-- The displayed Witt bracket, evaluated on two basis vectors as a finitely supported
coefficient function. The central term is absent when the indices do not sum to zero. -/
def wittBracketBasis (j k : ℤ) : ℤ →₀ ℂ :=
  Finsupp.single (j+k) ((j-k : ℤ) : ℂ)

theorem coprime_span_obstruction :
    (Nat.Coprime 1 720 ∧ Nat.Coprime 7 720) ∧ ¬ Nat.Coprime 8 720 ∧
    wittBracketBasis 1 7 8 = -6 := by
  refine ⟨by decide, by decide, ?_⟩
  norm_num [wittBracketBasis]

theorem complementary_span_obstruction :
    ¬ Nat.Coprime 8 720 ∧ Nat.Coprime 7 720 ∧ Nat.Coprime 1 720 ∧
    wittBracketBasis 8 (-7) 1 = 15 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num [wittBracketBasis]

theorem mode_one_normalization (c : ℝ) :
    Real.sqrt ((c / 12) * ((1:ℝ)^3 - 1)) = 0 := by simp

/-- In any associative-algebra realization of the degree-zero Virasoro relation,
setting L₀ to zero also kills every generator of nonzero degree. -/
theorem kill_zero_mode {A : Type*} [Ring A] [Algebra ℂ A] (L : ℤ → A)
    (h : ∀ k, L 0 * L k - L k * L 0 = (-(k:ℂ)) • L k) (h0 : L 0 = 0)
    (k : ℤ) (hk : k ≠ 0) : L k = 0 := by
  have he := h k
  rw [h0] at he
  have hz : (-(k:ℂ)) • L k = 0 := by simpa using he.symm
  exact (smul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (by exact_mod_cast hk))

/-- At degree one the Virasoro cocycle vanishes. Enforcing the proposed
central-only bracket there forces the degree-zero image, hence all modes, to vanish. -/
theorem central_only_at_one_collapses {A : Type*} [Ring A] [Algebra ℂ A]
    (L : ℤ → A) (hdeg : ∀ k, L 0 * L k - L k * L 0 = (-(k:ℂ)) • L k)
    (hpair : L 1 * L (-1) - L (-1) * L 1 = (2:ℂ) • L 0)
    (hvan : L 1 * L (-1) - L (-1) * L 1 = 0) : ∀ k, L k = 0 := by
  have h0 : L 0 = 0 := (smul_eq_zero.mp (hpair.symm.trans hvan)).resolve_left (by norm_num)
  intro k
  by_cases hk : k = 0
  · simpa [hk] using h0
  · exact kill_zero_mode L hdeg h0 k hk

section Polynomial
variable {ι : Type*}
abbrev Poly (ι : Type*) := MvPolynomial ι ℂ
def create (i : ι) (f : Poly ι) := X i * f
def annihilate (i : ι) (f : Poly ι) := pderiv i f
def number (i : ι) (f : Poly ι) := create i (annihilate i f)

theorem mixed_ccr [DecidableEq ι] (i j : ι) (f : Poly ι) :
    annihilate i (create j f) - create j (annihilate i f) = if i=j then f else 0 := by
  by_cases h : i=j
  · subst j; simp [annihilate,create]
  · simp [annihilate,create,h,Ne.symm h]

theorem annihilators_commute (i j : ι) (f : Poly ι) :
    annihilate i (annihilate j f) = annihilate j (annihilate i f) := pderiv_comm .. 

theorem creators_commute (i j : ι) (f : Poly ι) :
    create i (create j f) = create j (create i f) := mul_left_comm ..

theorem vacuum (i : ι) : annihilate i (1 : Poly ι) = 0 := pderiv_one

theorem number_monomial (i : ι) (m : ι →₀ ℕ) (c : ℂ) :
    number i (monomial m c) = m i • monomial m c := X_mul_pderiv_monomial

theorem total_number_monomial [Fintype ι] (m : ι →₀ ℕ) (c : ℂ) :
    ∑ i : ι, number i (monomial m c) = (∑ i : ι, m i) • monomial m c := by
  simp only [number_monomial, Finset.sum_smul]

/-- Linear polynomials form the one-particle sector, in Fourier-bin coordinates. -/
def oneParticle [Fintype ι] (b : ι → ℂ) : Poly ι := ∑ k, C (b k) * X k

theorem number_oneParticle [Fintype ι] (i : ι) (b : ι → ℂ) :
    number i (oneParticle b) = C (b i) * X i := by
  classical
  simp [number, create, annihilate, oneParticle, map_sum, pderiv_X, Pi.single_apply, mul_comm]

theorem sector_oneParticle [Fintype ι] [DecidableEq ι] (s : Finset ι) (b : ι → ℂ) :
    ∑ i ∈ s, number i (oneParticle b) = oneParticle (fun i => if i ∈ s then b i else 0) := by
  calc
    _ = ∑ i ∈ s, C (b i) * X i := sum_congr rfl (fun i _ => number_oneParticle i b)
    _ = _ := by simp [oneParticle, apply_ite C, ite_mul]

theorem coeff_oneParticle [Fintype ι] [DecidableEq ι] (b : ι → ℂ) (i : ι) :
    (oneParticle b).coeff (Finsupp.single i 1) = b i := by
  simp [oneParticle, coeff_C_mul, coeff_X, Finsupp.single_left_inj,
    mul_ite]
end Polynomial

abbrev Signal := ZMod 720 → ℂ

/-- Complete-period kernel convention: forward coefficients divided by 720. -/
def amplitude (x : Signal) (k : ZMod 720) := ZMod.dft x k / 720

def pairedMass (x : Signal) : ℝ := ∑ k ∈ paired, ‖amplitude x (k.val : ZMod 720)‖ ^ 2

/-- DFT mask onto all conductor-720 frequencies, followed by Fourier inversion. -/
def topProjection (x : Signal) : Signal :=
  ZMod.dft.symm (fun k : ZMod 720 => if k.val.Coprime 720 then ZMod.dft x k else 0)

def fullEnergy (x : Signal) : ℝ := ∑ t, ‖topProjection x t‖ ^ 2

open scoped ComplexConjugate

private theorem conj_phase (t : ZMod 720) :
    conj (ZMod.stdAddChar (-t)) = ZMod.stdAddChar t := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  simp

private theorem bin_parseval (x : Signal) :
    ∑ k, ‖ZMod.dft x k‖ ^ 2 = 720 * ∑ t, ‖x t‖ ^ 2 := by
  have inv (t : ZMod 720) :
      ∑ k, ZMod.stdAddChar (t*k) * ZMod.dft x k = 720 * x t := by
    have h := congrFun (ZMod.dft.symm_apply_apply x) t
    rw [ZMod.invDFT_apply] at h
    simp only [smul_eq_mul, Nat.cast_ofNat] at h
    simp_rw [mul_comm t] 
    linear_combination 720 * h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  calc
    _ = ∑ k : ZMod 720, ∑ t : ZMod 720,
        conj (x t) * (ZMod.stdAddChar (t*k) * ZMod.dft x k) := by
      apply sum_congr rfl
      intro k _
      conv_lhs => lhs; rw [ZMod.dft_apply]
      simp only [smul_eq_mul, map_sum, map_mul, conj_phase, sum_mul]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, inv]
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring

/-- For the 1/N amplitudes and the sum inner product, all primitive bins contribute
with the factor N. This is the measured norm on the one-particle sector. -/
theorem full_energy_all_bins (x : Signal) :
    fullEnergy x = 720 * ∑ k ∈ univ.filter (fun k : ZMod 720 => k.val.Coprime 720),
      ‖amplitude x k‖ ^ 2 := by
  have h := bin_parseval (topProjection x)
  change (∑ k, ‖ZMod.dft (topProjection x) k‖ ^ 2) = 720 * fullEnergy x at h
  simp only [topProjection, LinearEquiv.apply_symm_apply] at h
  rw [sum_filter]
  simp_rw [apply_ite (fun z : ℂ => ‖z‖) _ _ _, ite_pow, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  have scale (k : ZMod 720) :
      (if k.val.Coprime 720 then ‖ZMod.dft x k‖ ^ 2 else 0) =
      720^2 * (if k.val.Coprime 720 then ‖amplitude x k‖ ^ 2 else 0) := by
    split_ifs <;> norm_num [amplitude, norm_div]
    ring
  simp_rw [scale] at h
  rw [← mul_sum] at h
  linarith

/-- On degree one in all signed bins, the conductor number operator acts as the
actual Fourier conductor projector on the encoded signal. -/
theorem conductor_number_intertwines (x : Signal) :
    ∑ i ∈ (univ.filter (fun k : ZMod 720 => k.val.Coprime 720)),
      number i (oneParticle (amplitude x)) = oneParticle (amplitude (topProjection x)) := by
  rw [sector_oneParticle]
  apply congrArg oneParticle
  funext k
  simp only [amplitude, topProjection, LinearEquiv.apply_symm_apply, mem_filter,
    mem_univ, true_and]
  split_ifs <;> simp

/-- The standard coefficient inner product restricted to linear polynomials.
Without a restriction to degree one this form ignores all other degrees. -/
def oneParticleForm (f g : Poly (ZMod 720)) : ℝ :=
  (∑ k : ZMod 720, conj (f.coeff (Finsupp.single k 1)) *
    g.coeff (Finsupp.single k 1)).re

set_option maxRecDepth 12000 in
/-- The sum-scale conductor energy equals 720 times the unnormalized one-particle
number form in the 1/720 Fourier amplitude convention. -/
theorem energy_number_form (x : Signal) :
    fullEnergy x = 720 * oneParticleForm (oneParticle (amplitude x))
      (∑ i ∈ univ.filter (fun k : ZMod 720 => k.val.Coprime 720),
        number i (oneParticle (amplitude x))) := by
  rw [full_energy_all_bins, sector_oneParticle]
  congr 1
  simp only [oneParticleForm, coeff_oneParticle, Complex.re_sum, mem_filter,
    mem_univ, true_and, sum_filter]
  apply sum_congr rfl
  intro k _
  split_ifs
  · rw [← Complex.normSq_eq_conj_mul_self]
    change ‖amplitude x k‖ ^ 2 = Complex.normSq (amplitude x k)
    exact Complex.sq_norm _
  · simp

def spike (k : ZMod 720) : ℂ := if k = 719 then 720 else 0
def tone : Signal := ZMod.dft.symm spike

theorem tone_spectrum : ZMod.dft tone = spike := ZMod.dft.apply_symm_apply _

theorem tone_projected : topProjection tone = tone := by
  unfold topProjection tone
  congr 1
  funext k
  rw [ZMod.dft.apply_symm_apply]
  by_cases h : k = 719
  · subst k; simp [show (719 : ZMod 720).val.Coprime 720 by decide]
  · simp [spike,h]

theorem tone_values (t : ZMod 720) : tone t = ZMod.stdAddChar (719*t) := by
  rw [tone, ZMod.invDFT_apply]
  simp [spike, smul_eq_mul, mul_ite]
  ring

theorem tone_full_energy : fullEnergy tone = 720 := by
  simp [fullEnergy, tone_projected, tone_values, ZMod.stdAddChar_apply, ZMod.card]

theorem tone_paired_mass : pairedMass tone = 0 := by
  apply sum_eq_zero
  intro k hk
  have hn := (mem_filter.mp hk).2.2.1
  have h : (k.val : ZMod 720) ≠ 719 := by
    intro e
    have he := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt k.isLt] at he
    change k.val = 719 at he
    omega
  simp [amplitude,tone_spectrum,spike,h]

private lemma conj_dft_real (x : Signal) (hx : ∀ t, conj (x t) = x t) (k : ZMod 720) :
    conj (ZMod.dft x k) = ZMod.dft x (-k) := by
  simp [ZMod.dft_apply, smul_eq_mul, conj_phase, hx]

private def low (k : ZMod 720) : Prop := 1 ≤ k.val ∧ k.val ≤ 360 ∧ k.val.Coprime 720
private instance (k : ZMod 720) : Decidable (low k) := by unfold low; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem split_labels : ∀ k : ZMod 720,
    (k.val.Coprime 720 ↔ low k ∨ low (-k)) ∧ ¬ (low k ∧ low (-k)) := by decide

set_option maxRecDepth 12000 in
theorem full_energy_real_pairs (x : Signal) (hx : ∀ t, conj (x t) = x t) :
    fullEnergy x = 1440 * pairedMass x := by
  let f := fun k : ZMod 720 => ‖amplitude x k‖^2
  have even_f (k : ZMod 720) : f (-k) = f k := by
    simp [f, amplitude, ← conj_dft_real x hx]
  let g := fun k : ZMod 720 => if low k then f k else 0
  have pointwise (k : ZMod 720) :
      (if k.val.Coprime 720 then f k else 0) = g k + g (-k) := by
    obtain ⟨hc, hd⟩ := split_labels k
    by_cases hl : low k <;> by_cases hr : low (-k) <;> simp_all [g]
  have base : ∑ k, g k = pairedMass x := by
    unfold pairedMass paired
    rw [sum_filter]
    apply sum_congr rfl
    intro k _
    change (if low k then f k else 0) =
      (if low k then f (k.val : ZMod 720) else 0)
    rw [ZMod.natCast_zmod_val]
  have reindex : ∑ k, g (-k) = ∑ k, g k := Fintype.sum_equiv (Equiv.neg _) _ _ (by simp)
  rw [full_energy_all_bins, sum_filter]
  change 720 * (∑ k : ZMod 720, if k.val.Coprime 720 then f k else 0) = 1440 * pairedMass x
  simp_rw [pointwise]
  rw [sum_add_distrib, reindex, base]
  ring

theorem legacy_energy_counterexample :
    ∃ x : Signal, fullEnergy x = 720 ∧ pairedMass x = 0 :=
  ⟨tone,tone_full_energy,tone_paired_mass⟩

theorem ccr_on_paired_720 (i j : Mode) (f : Poly Mode) :
    annihilate i (create j f) - create j (annihilate i f) = if i=j then f else 0 :=
  mixed_ccr i j f

end
end FVLT.FockCheck
