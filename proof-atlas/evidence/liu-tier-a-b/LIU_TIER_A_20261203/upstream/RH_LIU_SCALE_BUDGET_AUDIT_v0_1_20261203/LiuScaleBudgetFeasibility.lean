import LiuOperatorSymmetry
import Prop7_10Normalization

/-!
# Liu Scale-Budget Feasibility, Parameter Windows, and Pillar Coupling

Formalizes the scalar-budget implications and feasibility windows verified numerically via
`fvlt-fourier v0.9.0` (`scale_budget_probe`):

1. `coupled_log_floor_necessary`: `128 ≤ log b_p` and `log b_p ≤ 2 * x ^ eps` force `64 ≤ x ^ eps`.
2. `aux_x1_window_nonempty`: for `1 ≤ x`, `0 < eps`, `2 ≤ x ^ (11 * eps / 12)`,
   `4 * x ^ (eps / 12) ≤ 2 * x ^ eps`.
3. `p7_10_arch_margin_of_bp_ge_x99`: `b_p ≥ x ^ 99` and `B = log b_p ≥ 128` imply Proposition 7.10's
   archimedean margin `4 * (f * a * B^3) + 2 * b_p + x^99 ≤ f * a * B^4` (for `f ≥ 1`, `x ≥ 1`).
4. `p5_2_short_absorbed_of_pillars`: `b_p ≥ 81`, `x1^4 ≤ b_p`, `j_gamma ≤ b_p`, and `s ≤ 4 D / b_p^2`
   imply Proposition 5.2's completion absorption `s * (2 * x1^2 * b_p^2 + j_gamma) ≤ D * b_p`.
5. `p47_1_cancellation_of_pillars`: combines `pillar2.hcov`, `p5_2.determinant`, and `pillar1.hdelta`
   to close `m * R ≤ 84 * fa * B^4 ≤ fa * B^5` cleanly whenever `B ≥ 128`.
6. `nonzero_defect_forces_dim_ge_bp_sq_div_four`: any strictly near-full tuple (`s ≥ 1`) under
   `s ≤ 4 D / b_p^2` forces ambient dimension `D ≥ b_p^2 / 4`.

Prepared by `vision` (Antigravity / Gemini) for `saphir`. Zero RH or GRH assumptions.
-/

noncomputable section

namespace RHAssembly.ScaleBudget

/-- Coupled elimination rule (`coupled.log_floor` in `scale_budget.py`):
`128 ≤ log b_p` and `log b_p ≤ 2 * x ^ eps` imply `64 ≤ x ^ eps`. -/
theorem coupled_log_floor_necessary {b_p x eps : ℝ}
    (hlow : 128 ≤ Real.log b_p) (hhi : Real.log b_p ≤ 2 * x ^ eps) :
    64 ≤ x ^ eps := by
  linarith

/-- Whenever `2 ≤ x ^ (11 * eps / 12)`, the auxiliary cutoff scale `x ^ (eps / 12)` leaves a
nonempty margin `4 * x ^ (eps / 12) ≤ 2 * x ^ eps` for `log b_p`. -/
theorem aux_x1_window_nonempty {x eps : ℝ} (hx : 1 ≤ x) (_heps : 0 < eps)
    (hgap : 2 ≤ x ^ (11 * eps / 12)) :
    4 * x ^ (eps / 12) ≤ 2 * x ^ eps := by
  have hx_pos : 0 < x := by linarith
  have hsplit : x ^ eps = x ^ (11 * eps / 12) * x ^ (eps / 12) := by
    rw [← Real.rpow_add hx_pos]
    congr 1
    ring
  have hpow_nn : 0 ≤ x ^ (eps / 12) := Real.rpow_nonneg hx_pos.le _
  calc
    4 * x ^ (eps / 12) = 2 * (2 * x ^ (eps / 12)) := by ring
    _ ≤ 2 * (x ^ (11 * eps / 12) * x ^ (eps / 12)) := by gcongr
    _ = 2 * x ^ eps := by rw [← hsplit]

/-- For `1 ≤ f`, `1 ≤ x`, `B = log b_p ≥ 128`, and `x ^ 99 ≤ b_p`, Proposition 7.10's archimedean
margin `4 * E_0 + 2 * b_p + x^99 ≤ L` holds automatically (`a = x * b_p`, `L = f * a * B^4`). -/
theorem p7_10_arch_margin_of_bp_ge_x99 {f x b_p : ℝ}
    (hf : 1 ≤ f) (hx : 1 ≤ x) (hB : 128 ≤ Real.log b_p) (hbp : 0 < b_p)
    (hdom : x ^ 99 ≤ b_p) :
    4 * (f * (x * b_p) * (Real.log b_p) ^ 3) + 2 * b_p + x ^ 99 ≤
      f * (x * b_p) * (Real.log b_p) ^ 4 := by
  set B : ℝ := Real.log b_p
  set a : ℝ := x * b_p
  have ha_ge_bp : b_p ≤ a := le_mul_of_one_le_left hbp.le hx
  have hBp : 0 ≤ B := by linarith
  have hBp3 : 1 ≤ B ^ 3 := one_le_pow₀ (by linarith)
  have hfa : 0 ≤ f * a := by
    have ha_nn : 0 ≤ a := hbp.le.trans ha_ge_bp
    exact mul_nonneg (by linarith) ha_nn
  have h3bp : 2 * b_p + x ^ 99 ≤ 3 * b_p := by linarith
  have h3a : 3 * b_p ≤ 3 * (f * a) := by
    have hbp_le_fa : b_p ≤ f * a := ha_ge_bp.trans (le_mul_of_one_le_left (hbp.le.trans ha_ge_bp) hf)
    linarith
  have h3faB3 : 3 * (f * a) ≤ 3 * (f * a * B ^ 3) := by
    have : f * a ≤ f * a * B ^ 3 := le_mul_of_one_le_right hfa hBp3
    linarith
  have h7 : 7 * (f * a * B ^ 3) ≤ B * (f * a * B ^ 3) := by
    refine mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hfa (by positivity))
  have hpow : B * (f * a * B ^ 3) = f * a * B ^ 4 := by ring
  linarith

/-- Proposition 5.2 completion absorption (`p5_2.short_absorbed`):
from `b_p ≥ 81`, `1 ≤ x1`, `x1^4 ≤ b_p`, `j_gamma ≤ b_p`, and `0 ≤ s ≤ 4 * D / b_p^2`, proves
`s * (2 * x1^2 * b_p^2 + j_gamma) ≤ D * b_p`. -/
theorem p5_2_short_absorbed_of_pillars {D b_p x1 j_gamma s : ℝ}
    (hD : 0 < D) (hbp : 81 ≤ b_p) (_hx1 : 1 ≤ x1) (hx1_pow : x1 ^ 4 ≤ b_p)
    (hj : j_gamma ≤ b_p) (hs_nn : 0 ≤ s) (hs_le : s ≤ 4 * D / b_p ^ 2) :
    s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma) ≤ D * b_p := by
  have hbp_pos : 0 < b_p := by linarith
  have hbp2_pos : 0 < b_p ^ 2 := by positivity
  have hx1_sq_nn : 0 ≤ x1 ^ 2 := sq_nonneg x1
  have hj_nn_bound : 2 * x1 ^ 2 * b_p ^ 2 + j_gamma ≤ 2 * x1 ^ 2 * b_p ^ 2 + b_p := by linarith
  have hterm_nn : 0 ≤ 2 * x1 ^ 2 * b_p ^ 2 + j_gamma ∨ 2 * x1 ^ 2 * b_p ^ 2 + j_gamma ≤ 0 :=
    le_total 0 _
  rcases hterm_nn with hpos | hneg
  · have hmul :
        s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma) ≤ (4 * D / b_p ^ 2) * (2 * x1 ^ 2 * b_p ^ 2 + b_p) := by
      exact mul_le_mul hs_le hj_nn_bound hpos (by positivity)
    have hdiv :
        (4 * D / b_p ^ 2) * (2 * x1 ^ 2 * b_p ^ 2 + b_p) = D * (8 * x1 ^ 2 + 4 / b_p) := by
      field_simp [hbp_pos.ne']
      ring
    have hquad : (8 * x1 ^ 2) ^ 2 ≤ (b_p - 1) ^ 2 := by
      have h1 : (8 * x1 ^ 2) ^ 2 = 64 * x1 ^ 4 := by ring
      have h2 : 64 * x1 ^ 4 ≤ 64 * b_p := by linarith
      have h3 : 64 * b_p ≤ (b_p - 1) ^ 2 := by nlinarith
      exact h1.symm ▸ h2.trans h3
    have hx_le : 8 * x1 ^ 2 ≤ b_p - 1 := by nlinarith
    have h4bp : 4 / b_p ≤ 1 := by
      rw [div_le_one hbp_pos]
      linarith
    have hbracket : 8 * x1 ^ 2 + 4 / b_p ≤ b_p := by linarith
    calc
      s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma)
          ≤ D * (8 * x1 ^ 2 + 4 / b_p) := by rw [← hdiv]; exact hmul
      _ ≤ D * b_p := mul_le_mul_of_nonneg_left hbracket hD.le
  · have hle0 : s * (2 * x1 ^ 2 * b_p ^ 2 + j_gamma) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs_nn hneg
    exact hle0.trans (mul_nonneg hD.le hbp_pos.le)

/-- Closes the coupled scalar loop `pillar2.hcov` + `p5_2.determinant` + `pillar1.hdelta` -> `m * R ≤ fa * B^5`
whenever `B ≥ 128` and `0 ≤ A - m * R + fa * B^4`. -/
theorem p47_1_cancellation_of_pillars {D B fa A n_d I0 c delta m R : ℝ}
    (hD : 0 < D) (hB : 128 ≤ B) (hfa : 0 ≤ fa)
    (hnd : n_d ≤ D) (hI0 : I0 ≤ 40 * fa * B ^ 4)
    (hp52 : D * (A - 3 * (fa * B ^ 4)) ≤ c + 2 * delta)
    (hcov : c ≤ n_d * (A - m * R + fa * B ^ 4))
    (hrem_nn : 0 ≤ A - m * R + fa * B ^ 4)
    (hdelta : delta ≤ D * I0) :
    m * R ≤ fa * B ^ 5 := by
  have hcD : c ≤ D * (A - m * R + fa * B ^ 4) :=
    hcov.trans (mul_le_mul_of_nonneg_right hnd hrem_nn)
  have hdeltaD : 2 * delta ≤ 2 * D * (40 * fa * B ^ 4) := by
    have := mul_le_mul_of_nonneg_left hI0 hD.le
    linarith
  have hcomb : D * (A - 3 * (fa * B ^ 4)) ≤ D * (A - m * R + fa * B ^ 4) + 80 * D * (fa * B ^ 4) := by
    linarith
  have hdiv : A - 3 * (fa * B ^ 4) ≤ (A - m * R + fa * B ^ 4) + 80 * (fa * B ^ 4) := by
    have hrew1 : D * (A - 3 * (fa * B ^ 4)) ≤ D * ((A - m * R + fa * B ^ 4) + 80 * (fa * B ^ 4)) := by
      linarith
    exact le_of_mul_le_mul_left hrew1 hD
  have hmR84 : m * R ≤ 84 * (fa * B ^ 4) := by linarith
  have hB4_nn : 0 ≤ fa * B ^ 4 := mul_nonneg hfa (by positivity)
  calc
    m * R ≤ 84 * (fa * B ^ 4) := hmR84
    _ ≤ B * (fa * B ^ 4) := mul_le_mul_of_nonneg_right (by linarith) hB4_nn
    _ = fa * B ^ 5 := by ring

/-- Any strictly proper sub-tuple defect (`1 ≤ s`) under `s ≤ 4 * D / b_p^2` forces `b_p^2 / 4 ≤ D`. -/
theorem nonzero_defect_forces_dim_ge_bp_sq_div_four {D b_p s : ℝ}
    (hbp : 0 < b_p) (hs1 : 1 ≤ s) (hs_le : s ≤ 4 * D / b_p ^ 2) :
    b_p ^ 2 / 4 ≤ D := by
  have hbp2 : 0 < b_p ^ 2 := by positivity
  have h1 : 1 ≤ 4 * D / b_p ^ 2 := hs1.trans hs_le
  rw [le_div_iff₀ hbp2] at h1
  linarith

end RHAssembly.ScaleBudget
