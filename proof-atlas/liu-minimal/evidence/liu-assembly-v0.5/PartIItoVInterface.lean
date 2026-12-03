import PartVIDirichletAP

/-!
# Liu (arXiv:2611.38136v1) Parts II–V Three-Pillar Interface & Exact Algebraic Stall Analysis

Factorizes the single remaining hypothesis `hPartsII_V` of `PartVIDirichletAP.rh_of_liu_parts_II_to_V_only`
into Liu's three mathematical pillars:

1. `ProductFormulaLowerBoundWitness`: adelic product-formula lower bound and short-vector /
   archimedean remainder inequalities (Parts III–IV & §45).
2. `CovolumeUpperBoundWitness`: rank-`n_d` sublattice covolume upper bound and `Prop 5.3`
   index/rank bounds (Parts II & IV).
3. `MultiplicityFloorAndScaleWitness`: `Prop 44.3` (`C9`) trace / multiplicity lower bound
   `√⌊y⌋ ≤ m` and `Prop 47.1` Mellin error bounds on `liuRemainder` (Part V & §47).

Also proves:
- `exists_strip_params_of_beta`: the strip parameters `(ε, X0)` required by Part VI exist
  unconditionally for any `1 / 2 < β < 1` and `φ ≥ 0` (the strip tuning does not stall).
- `rh_of_liu_three_pillar_witness` & `rh_of_liu_18480_three_pillar_witness`: clean routing from
  `PartsIItoVAsymptoticObligation` to `RiemannHypothesis`.
- `parts_II_to_V_witness_implies_explicit_remainder_bound`: ANY inhabitant of
  `PartsIItoVThreePillarWitness q0 d y ε φ` (for `y ≥ 2`, `0 < ε < 1/100`, `0 ≤ φ`)
  mathematically forces `liuRemainder q0 (legendreSym d) (liuCSub q0 d) ⌊y⌋ ≤ (64 φ + 3) ⌊y⌋^(-1/2 + 6ε)`.
- `parts_II_to_V_algebraic_stall_of_large_remainder`: contrapositive formal stall theorem
  showing that `PartsIItoVThreePillarWitness` cannot be constructed algebraically alone
  without supplying genuine square-root prime-in-AP remainder cancellation.

Attribution:
- Mathematical source: Baiying Liu (`arXiv:2611.38136v1`, Parts II–V, §§5, 44–47).
- Prepared for `saphir` (Vision seat). No RH or GRH assumptions are smuggled anywhere.
-/

noncomputable section

namespace RHAssembly.PartsIItoV

open RHAssembly RHAssembly.LiuSpine RHAssembly.PartVI RHAssembly.PartVI.AnalyticBridge
  RHAssembly.PartVI.Prop46_2 RHAssembly.PartVI.DirichletAP

/-! ### 1. Three-Pillar Decomposition of Liu's Parts II–V Witness -/

/-- **Pillar 1 (`Parts III–IV & §45`):** Adelic product-formula lower bound on the auxiliary
linear forms and parameter hierarchy (`b_p`, `log b_p ≥ 128`, `j_Z`, `j_gamma`, `delta`, `s`, `x1`). -/
structure ProductFormulaLowerBoundWitness (b_p A D f a : ℝ) : Type where
  c : ℝ
  delta : ℝ
  s : ℝ
  j_gamma : ℝ
  j_Z : ℝ
  x1 : ℝ
  hb_p_ge : 3 ≤ b_p
  hlog_bp : 128 ≤ Real.log b_p
  hb_p_le : b_p ≤ f * a * (Real.log b_p) ^ 4
  hD_pos : 0 < D
  hfa_nonneg : 0 ≤ f * a
  hprod : 0 ≤ c + 2 * delta + s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma) + j_Z
  hjZ : j_Z ≤ D * (b_p + f * a * (Real.log b_p) ^ 4 - A)
  hj_gamma : j_gamma ≤ b_p
  hx1_ge : 1 ≤ x1
  hx1_pow4 : x1 ^ 4 ≤ b_p
  hs_nonneg : 0 ≤ s
  hs_le : s ≤ 4 * D / b_p ^ 2
  hdelta : delta ≤ D * (10 * (f * a) * (Real.log b_p) ^ 3 * Real.log (1 + 2 * b_p ^ 2))
  hAL : 0 ≤ A + f * a * (Real.log b_p) ^ 4

/-- **Pillar 2 (`Parts II & IV, Prop 5.3`):** Rank-`n_d` sublattice covolume upper bound
relating the trace form `c` to the shifted linear combination `A - m * R + L`. -/
structure CovolumeUpperBoundWitness (b_p A D f a c m R : ℝ) : Type where
  n_d : ℝ
  hcov : c ≤ n_d * (A - m * R + f * a * (Real.log b_p) ^ 4)
  hn_lower : (1 - 4 / b_p ^ 2) * D ≤ n_d
  hn_upper : n_d ≤ D

/-- **Pillar 3 (`Part V C9 Prop 44.3 & §47`):** Multiplicity floor `√⌊y⌋ ≤ m` paired with the
one-sided Mellin identity `R = a v (R_{q0} - R_{q0,x1}) + a u R_{1,x1}` and logarithmic-scale
control `log b_p ≤ 2 ⌊y⌋^ε`. -/
structure MultiplicityFloorAndScaleWitness
    (q0 d : ℕ) [Fact d.Prime] (y ε φ b_p f a m R : ℝ) : Type where
  u : ℝ
  v : ℝ
  R_q0_x1 : ℝ
  R_1_x1 : ℝ
  hR_eq :
    R =
      a * v *
        (liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (liuCSub q0 d)
          (Nat.floor y : ℝ) - R_q0_x1) +
      a * u * R_1_x1
  ha_pos : 0 < a
  hv_pos : 0 < v
  hm_pos : 0 < m
  hu_nonneg : 0 ≤ u
  huv : u / v ≤ Real.log b_p
  hf : f = φ * u
  hB_le : Real.log b_p ≤ 2 * (Nat.floor y : ℝ) ^ ε
  hm_le : Real.sqrt (Nat.floor y : ℝ) ≤ m
  h_aux1 : |R_q0_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ)
  h_aux2 : |R_1_x1| ≤ (Nat.floor y : ℝ) ^ (-2 : ℝ)

/-- **Unified Three-Pillar Parts II–V Witness** for `(q0, d)` at real cutoff `y` and strip
parameters `(ε, φ)`. -/
structure PartsIItoVThreePillarWitness
    (q0 d : ℕ) [Fact d.Prime] (y ε φ : ℝ) : Type where
  b_p : ℝ
  A : ℝ
  D : ℝ
  f : ℝ
  a : ℝ
  m : ℝ
  R : ℝ
  pillar1 : ProductFormulaLowerBoundWitness b_p A D f a
  pillar2 : CovolumeUpperBoundWitness b_p A D f a pillar1.c m R
  pillar3 : MultiplicityFloorAndScaleWitness q0 d y ε φ b_p f a m R

/-- **The Single Remaining Open Obligation (`PartsIItoVAsymptoticObligation`):**
Existence of the asymptotic Parts II–V three-pillar witness on `LiuPrimeClass q0 d0` for all
zero-free strip parameters `1/2 < β < 1`, `H0 > 0`. -/
def PartsIItoVAsymptoticObligation (q0 d0 : ℕ) : Prop :=
  ∀ (β H0 : ℝ), 1 / 2 < β → β < 1 → 0 < H0 →
    ∀ d ∈ LiuPrimeClass q0 d0, ∀ [Fact d.Prime],
      ∃ ε φ X0 : ℝ,
        0 < ε ∧ ε < 1 / 100 ∧ -(1 / 2 : ℝ) + 6 * ε < β - 1 ∧
        0 ≤ φ ∧ 2 ≤ X0 ∧
        2 * (64 * φ + 3) + 2 * (Real.log 4 + 4) ≤ X0 ^ ((β - 1) - (-(1 / 2 : ℝ) + 6 * ε)) ∧
        (∀ y : ℝ, X0 ≤ y → Nonempty (PartsIItoVThreePillarWitness q0 d y ε φ))

/-! ### 2. Unconditional Strip Parameter Selection (`exists_strip_params_of_beta`) -/

/-- The strip parameters `(ε, X0)` required by Part VI exist unconditionally for every
`1 / 2 < β < 1` and `φ ≥ 0`: the strip-cutoff side never stalls. -/
theorem exists_strip_params_of_beta {β φ : ℝ}
    (hβ_gt : 1 / 2 < β) (_hβ_lt : β < 1) (_hφ : 0 ≤ φ) :
    ∃ ε X0 : ℝ,
      0 < ε ∧ ε < 1 / 100 ∧ -(1 / 2 : ℝ) + 6 * ε < β - 1 ∧
      2 ≤ X0 ∧
      2 * (64 * φ + 3) + 2 * (Real.log 4 + 4) ≤ X0 ^ ((β - 1) - (-(1 / 2 : ℝ) + 6 * ε)) := by
  let ε : ℝ := min (1 / 200 : ℝ) ((β - 1 / 2) / 12)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_top : ε < 1 / 100 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_band : -(1 / 2 : ℝ) + 6 * ε < β - 1 := by
    have h1 : ε ≤ (β - 1 / 2) / 12 := min_le_right _ _
    linarith
  let t : ℝ := (β - 1) - (-(1 / 2 : ℝ) + 6 * ε)
  have ht_pos : 0 < t := sub_pos.mpr hε_band
  let K : ℝ := 2 * (64 * φ + 3) + 2 * (Real.log 4 + 4)
  have hK1_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hK1_ge1 : 1 ≤ max K 1 := le_max_right K 1
  let X0 : ℝ := max 2 ((max K 1) ^ t⁻¹)
  have hX0_ge2 : 2 ≤ X0 := le_max_left _ _
  have hpow_ge1 : 1 ≤ (max K 1) ^ t⁻¹ :=
    Real.one_le_rpow hK1_ge1 (inv_nonneg.mpr ht_pos.le)
  have hX0_ge_base : (max K 1) ^ t⁻¹ ≤ X0 := le_max_right _ _
  have hX0_pow : K ≤ X0 ^ t := by
    calc
      K ≤ max K 1 := le_max_left K 1
      _ = ((max K 1) ^ t⁻¹) ^ t := by
            rw [← Real.rpow_mul hK1_pos.le, inv_mul_cancel₀ ht_pos.ne', Real.rpow_one]
      _ ≤ X0 ^ t :=
            Real.rpow_le_rpow (by linarith) hX0_ge_base ht_pos.le
  exact ⟨ε, X0, hε_pos, hε_top, hε_band, hX0_ge2, hX0_pow⟩

/-! ### 3. Clean Routing to `RiemannHypothesis` (Zero SMUGGLED RH/GRH) -/

/-- Converts a `PartsIItoVAsymptoticObligation q0 d0` proof directly into `RiemannHypothesis`
using the unconditionally closed Part VI chain `PartVIDirichletAP.rh_of_liu_parts_II_to_V_only`. -/
theorem rh_of_liu_three_pillar_witness {q0 d0 : ℕ}
    (hmod : LiuModulusHyp q0 d0) [NeZero q0]
    (hParts : PartsIItoVAsymptoticObligation q0 d0) :
    RiemannHypothesis := by
  refine rh_of_liu_parts_II_to_V_only hmod ?_
  intro β H0 hβ_gt hβ_lt hH0 d hd _
  obtain ⟨ε, φ, X0, hε_pos, hε_top, hε_band, hφ, hX0_ge2, hX0_pow, hw⟩ :=
    hParts β H0 hβ_gt hβ_lt hH0 d hd
  refine ⟨ε, φ, X0, hε_pos, hε_top, hε_band, hφ, hX0_ge2, hX0_pow, ?_⟩
  intro y hy
  obtain ⟨w⟩ := hw y hy
  exact ⟨w.pillar1.c, w.pillar1.delta, w.pillar1.s, w.pillar1.j_gamma, w.pillar1.j_Z,
    w.D, w.b_p, w.A, w.pillar2.n_d, w.m, w.R, w.f, w.a,
    w.pillar3.u, w.pillar3.v, w.pillar3.R_q0_x1, w.pillar3.R_1_x1, w.pillar1.x1,
    w.pillar1.hb_p_ge, w.pillar1.hlog_bp, w.pillar1.hb_p_le, w.pillar1.hD_pos, w.pillar1.hfa_nonneg,
    w.pillar1.hprod, w.pillar1.hjZ, w.pillar1.hj_gamma, w.pillar1.hx1_ge, w.pillar1.hx1_pow4,
    w.pillar1.hs_nonneg, w.pillar1.hs_le, w.pillar2.hcov, w.pillar1.hdelta, w.pillar2.hn_lower,
    w.pillar2.hn_upper, w.pillar1.hAL, w.pillar3.hR_eq, w.pillar3.ha_pos, w.pillar3.hv_pos,
    w.pillar3.hm_pos, w.pillar3.hu_nonneg, w.pillar3.huv, w.pillar3.hf, w.pillar3.hB_le,
    w.pillar3.hm_le, w.pillar3.h_aux1, w.pillar3.h_aux2⟩

/-- Specialized canonical `(q0 = 18480, d0 = 9239)` three-pillar RH theorem. -/
theorem rh_of_liu_18480_three_pillar_witness
    (hParts : PartsIItoVAsymptoticObligation 18480 9239) :
    RiemannHypothesis :=
  rh_of_liu_three_pillar_witness liu_modulus_hyp_18480 hParts

/-! ### 4. Formal Algebraic Stall Equivalence (Why Parts II–V Cannot Be Discharged Purely Algebraically) -/

/-- **Remainder Cancellation Forced by Any Witness:**
If a `PartsIItoVThreePillarWitness q0 d y ε φ` exists at `y ≥ 2`, `0 < ε < 1/100`, `0 ≤ φ`,
then the concrete Legendre prime-in-AP remainder MUST satisfy Liu's square-root envelope
`liuRemainder q0 (legendreSym d) (liuCSub q0 d) ⌊y⌋ ≤ (64 φ + 3) ⌊y⌋^(-1/2 + 6ε)`. -/
theorem parts_II_to_V_witness_implies_explicit_remainder_bound
    {q0 d : ℕ} [Fact d.Prime] {y ε φ : ℝ}
    (hy : 2 ≤ y) (hε_pos : 0 < ε) (hε_top : ε < 1 / 100) (hφ : 0 ≤ φ)
    (w : PartsIItoVThreePillarWitness q0 d y ε φ) :
    liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (liuCSub q0 d) (Nat.floor y : ℝ) ≤
      (64 * φ + 3) * (Nat.floor y : ℝ) ^ (-(1 / 2 : ℝ) + 6 * ε) := by
  have hy_nonneg : 0 ≤ y := by linarith
  have hfl_ge2 : (2 : ℝ) ≤ (Nat.floor y : ℝ) := by
    have hnat : 2 ≤ Nat.floor y := Nat.le_floor (by exact_mod_cast hy)
    exact_mod_cast hnat
  have hfl_ge1 : (1 : ℝ) ≤ (Nat.floor y : ℝ) := by linarith
  have hb_pos : 0 < w.b_p := by linarith [w.pillar1.hb_p_ge]
  have hlog_le_b : Real.log w.b_p ≤ w.b_p := by
    linarith [Real.log_le_sub_one_of_pos hb_pos]
  have hb_ge_128 : 128 ≤ w.b_p := le_trans w.pillar1.hlog_bp hlog_le_b
  have hlog_pow4_pos : 0 < (Real.log w.b_p) ^ 4 := by
    have hB_pos : 0 < Real.log w.b_p := by linarith [w.pillar1.hlog_bp]
    positivity
  have hL_nonneg : 0 ≤ w.f * w.a * (Real.log w.b_p) ^ 4 :=
    mul_nonneg w.pillar1.hfa_nonneg hlog_pow4_pos.le
  have h53 :=
    prop_5_3_index_and_rank_bounds w.pillar1.hb_p_ge rfl w.pillar1.hlog_bp
      w.pillar1.hD_pos w.pillar1.hfa_nonneg rfl rfl
  have hshort_aux :
      w.pillar1.s * (2 * w.pillar1.x1 ^ 2 * w.b_p ^ 2 + w.b_p) ≤ w.D * w.b_p :=
    section_45_short_vector_bound w.pillar1.hD_pos.le w.pillar1.hx1_ge hb_ge_128
      w.pillar1.hx1_pow4 w.pillar1.hs_nonneg w.pillar1.hs_le
  have hshort_jgamma :
      w.pillar1.s * (2 * w.pillar1.x1 ^ 2 * w.b_p ^ 2 + w.pillar1.j_gamma) ≤
        w.pillar1.s * (2 * w.pillar1.x1 ^ 2 * w.b_p ^ 2 + w.b_p) := by
    refine mul_le_mul_of_nonneg_left ?_ w.pillar1.hs_nonneg
    linarith [w.pillar1.hj_gamma]
  have hsb : w.pillar1.s * (2 * w.pillar1.x1 ^ 2 * w.b_p ^ 2 + w.pillar1.j_gamma) ≤ w.D * w.b_p :=
    hshort_jgamma.trans hshort_aux
  have hn_half : w.D / 2 ≤ w.pillar2.n_d := h53.1.trans w.pillar2.hn_lower
  let inp :
      PartII_to_V_IntegerScaleInput
        (fun _ x => liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (liuCSub q0 d) x)
        d (Nat.floor y : ℝ) ε φ :=
    { c := w.pillar1.c
      delta := w.pillar1.delta
      s := w.pillar1.s
      b_short := 2 * w.pillar1.x1 ^ 2 * w.b_p ^ 2
      j_gamma := w.pillar1.j_gamma
      j_Z := w.pillar1.j_Z
      D := w.D
      b := w.b_p
      L := w.f * w.a * (Real.log w.b_p) ^ 4
      A := w.A
      n := w.pillar2.n_d
      m := w.m
      R := w.R
      I0 := 10 * (w.f * w.a) * (Real.log w.b_p) ^ 3 * Real.log (1 + 2 * w.b_p ^ 2)
      f := w.f
      a := w.a
      B := Real.log w.b_p
      u := w.pillar3.u
      v := w.pillar3.v
      R_q0_x1 := w.pillar3.R_q0_x1
      R_1_x1 := w.pillar3.R_1_x1
      hD_pos := w.pillar1.hD_pos
      hprod := w.pillar1.hprod
      hjZ := w.pillar1.hjZ
      hsb := hsb
      hbL := w.pillar1.hb_p_le
      hcov := w.pillar2.hcov
      hind := w.pillar1.hdelta
      hnD := w.pillar2.hn_upper
      hAL := w.pillar1.hAL
      hn_half := hn_half
      hI0_nonneg := h53.2.1
      hI0 := h53.2.2
      hL_nonneg := hL_nonneg
      hL_def := rfl
      hB_ge := w.pillar1.hlog_bp
      hfa := w.pillar1.hfa_nonneg
      hR_eq := w.pillar3.hR_eq
      ha := w.pillar3.ha_pos
      hv := w.pillar3.hv_pos
      hm := w.pillar3.hm_pos
      hu_nonneg := w.pillar3.hu_nonneg
      hphi := hφ
      huv := w.pillar3.huv
      hf := w.pillar3.hf
      hx := hfl_ge1
      hε_pos := hε_pos
      hε_top := hε_top
      hB_le := w.pillar3.hB_le
      hm_le := w.pillar3.hm_le
      h_aux1 := w.pillar3.h_aux1
      h_aux2 := w.pillar3.h_aux2 }
  exact integer_remainder_of_parts_II_to_V inp

/-- **Formal Contrapositive Stall Theorem (`parts_II_to_V_algebraic_stall_of_large_remainder`):**
If `liuRemainder q0 (legendreSym d) (liuCSub q0 d) ⌊y⌋` exceeds the target square-root envelope
`(64 φ + 3) ⌊y⌋^(-1/2 + 6ε)`, then NO `PartsIItoVThreePillarWitness q0 d y ε φ` can exist.
Hence closing Parts II–V is mathematically at least as strong as establishing Liu's one-sided
square-root remainder bound for primes in arithmetic progressions mod `q0` twisted by `(d / ·)`. -/
theorem parts_II_to_V_algebraic_stall_of_large_remainder
    {q0 d : ℕ} [Fact d.Prime] {y ε φ : ℝ}
    (hy : 2 ≤ y) (hε_pos : 0 < ε) (hε_top : ε < 1 / 100) (hφ : 0 ≤ φ)
    (hlarge :
      (64 * φ + 3) * (Nat.floor y : ℝ) ^ (-(1 / 2 : ℝ) + 6 * ε) <
        liuRemainder q0 (fun n => (legendreSym d (n : ℤ) : ℝ)) (liuCSub q0 d) (Nat.floor y : ℝ)) :
    IsEmpty (PartsIItoVThreePillarWitness q0 d y ε φ) :=
  ⟨fun w =>
    not_lt_of_ge (parts_II_to_V_witness_implies_explicit_remainder_bound hy hε_pos hε_top hφ w)
      hlarge⟩

end RHAssembly.PartsIItoV
