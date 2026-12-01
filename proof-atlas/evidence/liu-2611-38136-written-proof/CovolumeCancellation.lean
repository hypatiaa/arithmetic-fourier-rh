import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Product-Formula Scale Cancellation and Remainder Bounds

Formalizes the algebraic scale-cancellation core of Baiying Liu,
*On a complete written proof of the Riemann Hypothesis* (`arXiv:2611.38136v1`,
27 Nov 2026; following Sernau [65] and Alpöge [3]), combining Proposition 23.1
(`p. 266`), Section 3.5 (`p. 23`), Section 45 (`p. 546`), Proposition 5.3, and
Proposition 47.1 (`p. 550`).

In Liu's proof, no local prime/Möbius pair cancellation is proved inside a band.
Instead, placing `-m * R` in the archimedean covolume exponent of `n ≥ D/2`
translated theta lifts (`Cov(y) ≤ n(A - m R + L)`) and pairing against the global
product-formula lower determinant bound (`D(A - 3L) ≤ c + 2δ`) cancels the main
scale `A` with sign `(n - D)(A + L) ≤ 0`, leaving `m R ≤ f a B^5`. With chain
length `m ≥ √x`, this yields the explicit one-sided remainder bound
`R_{d,q0}(y) ≤ C y^(-1/2 + 6ε)`.

Attribution:
- Mathematical source: Baiying Liu (`arXiv:2611.38136v1`, §§3.5, 5, 23, 45, 47).
- Formalization workspace preparation for `saphir` (Vision seat).
-/

namespace BaiyingLiu.CovolumeCancellation

/-- Product-formula elimination step (Liu Section 3.5 p. 23 & Section 45 p. 546):
from Proposition 23.1 (`0 ≤ c + 2δ + s(b_short + j_γ) + j_Z`) and the
height/dimension bounds `j_Z ≤ D(b + L - A)`, `s(b_short + j_γ) ≤ D * b`, `b ≤ L`,
deduce `D(A - 3L) ≤ c + 2δ`. -/
theorem product_formula_lower_bound {c delta s b_short j_gamma j_Z D b L A : ℝ}
    (hD : 0 ≤ D)
    (hprod : 0 ≤ c + 2 * delta + s * (b_short + j_gamma) + j_Z)
    (hjZ : j_Z ≤ D * (b + L - A))
    (hsb : s * (b_short + j_gamma) ≤ D * b)
    (hbL : b ≤ L) :
    D * (A - 3 * L) ≤ c + 2 * delta := by
  have hDbL : D * b ≤ D * L := mul_le_mul_of_nonneg_left hbL hD
  linarith

/-- Scale cancellation step (Liu Section 3.5 p. 23 & Section 45 p. 546):
since `n ≤ D` and `A + L ≥ 0`, subtracting `D(A - 3L) ≤ n(A - m R + L) + 2 D I0`
cancels the main scale `A` (`(n - D)(A + L) ≤ 0`), yielding
`n * m * R ≤ D * (4 * L + 2 * I0)`. -/
theorem scale_cancellation {D n m R A L I0 c delta : ℝ}
    (hlower : D * (A - 3 * L) ≤ c + 2 * delta)
    (hcov : c ≤ n * (A - m * R + L))
    (hind : delta ≤ D * I0)
    (hnD : n ≤ D)
    (hAL : 0 ≤ A + L) :
    n * m * R ≤ D * (4 * L + 2 * I0) := by
  have hcomb : D * (A - 3 * L) ≤ n * (A + L) - n * m * R + 2 * (D * I0) := by
    nlinarith
  have hcancel : (n - D) * (A + L) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnD) hAL
  linarith

/-- Liu Proposition 5.3 cancellation step (`p. 23`): from `n ≥ D/2`, `I0 ≤ 30 * L`,
`L = f * a * B^4`, and `B ≥ 128`, deduce both `m * R ≤ 8 * L + 4 * I0` and
`m * R ≤ f * a * B^5` (using `8 + 4 * 30 = 128`). -/
theorem proposition_5_3_bound {D n m R L I0 f a B : ℝ}
    (hD_pos : 0 < D)
    (hn_half : D / 2 ≤ n)
    (hscaled : n * m * R ≤ D * (4 * L + 2 * I0))
    (hI0_nonneg : 0 ≤ I0)
    (hI0 : I0 ≤ 30 * L)
    (_hL_nonneg : 0 ≤ L)
    (hL_def : L = f * a * B ^ 4)
    (hB : 128 ≤ B)
    (hfa : 0 ≤ f * a) :
    m * R ≤ 8 * L + 4 * I0 ∧ m * R ≤ f * a * B ^ 5 := by
  have h_first : m * R ≤ 8 * L + 4 * I0 := by
    by_cases hmR : 0 ≤ m * R
    · have h1 : (D / 2) * (m * R) ≤ n * (m * R) := mul_le_mul_of_nonneg_right hn_half hmR
      have h2 : (D / 2) * (m * R) ≤ D * (4 * L + 2 * I0) := by
        rw [← mul_assoc]
        linarith
      nlinarith
    · have hmR0 : m * R < 0 := lt_of_not_ge hmR
      linarith
  refine ⟨h_first, ?_⟩
  have h128L : 8 * L + 4 * I0 ≤ 128 * L := by linarith
  have hB4 : 0 ≤ B ^ 4 := by positivity
  calc
    m * R ≤ 8 * L + 4 * I0 := h_first
    _ ≤ 128 * L := h128L
    _ = (f * a) * (128 * B ^ 4) := by rw [hL_def]; ring
    _ ≤ (f * a) * (B * B ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ hfa
        exact mul_le_mul_of_nonneg_right hB hB4
    _ = f * a * B ^ 5 := by ring

/-- Algebraic reduction in the proof of Proposition 47.1 (`p. 550`):
from `R = a * v * (R_q0_x - R_q0_x1) + a * u * R_1_x1`, `u / v ≤ B`, `f = φ * u`,
and `m * R ≤ f * a * B^5`, isolate `R_q0_x ≤ φ * B^6 / m + |R_q0_x1| + B * |R_1_x1|`. -/
theorem remainder_bound_from_covolume {R a u v m B f phi R_q0_x R_q0_x1 R_1_x1 : ℝ}
    (hR_eq : R = a * v * (R_q0_x - R_q0_x1) + a * u * R_1_x1)
    (ha : 0 < a) (hv : 0 < v) (hm : 0 < m)
    (hu_nonneg : 0 ≤ u) (hphi : 0 ≤ phi) (huv : u / v ≤ B)
    (hf : f = phi * u) (hprop : m * R ≤ f * a * B ^ 5) :
    R_q0_x ≤ phi * B ^ 6 / m + |R_q0_x1| + B * |R_1_x1| := by
  have hmav : 0 < m * (a * v) := by positivity
  have hm_ne : m ≠ 0 := hm.ne'
  have hv_ne : v ≠ 0 := hv.ne'
  have hcomb : m * (a * v) * (R_q0_x - R_q0_x1) ≤
      m * (a * v) * ((phi * (u / v) * B ^ 5 / m) + (u / v) * (-R_1_x1)) := by
    have hr1 : m * R = m * (a * v) * (R_q0_x - R_q0_x1) + m * (a * u * R_1_x1) := by
      rw [hR_eq]; ring
    have hf1 : f * a * B ^ 5 = phi * u * a * B ^ 5 := by rw [hf]
    have hid : m * (a * v) * ((phi * (u / v) * B ^ 5 / m) + (u / v) * (-R_1_x1)) =
        phi * u * a * B ^ 5 - m * (a * u * R_1_x1) := by
      field_simp [hm_ne, hv_ne]
      ring
    linarith
  have hdiv : R_q0_x - R_q0_x1 ≤ (phi * (u / v) * B ^ 5 / m) + (u / v) * (-R_1_x1) :=
    le_of_mul_le_mul_left hcomb hmav
  have huv_nonneg : 0 ≤ u / v := div_nonneg hu_nonneg hv.le
  have hB_nonneg : 0 ≤ B := le_trans huv_nonneg huv
  have hB5 : 0 ≤ B ^ 5 := by positivity
  have h1 : phi * (u / v) * B ^ 5 / m ≤ phi * B ^ 6 / m := by
    have hp : phi * (u / v) * B ^ 5 ≤ phi * B * B ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv hphi) hB5
    have hpow : phi * B * B ^ 5 = phi * B ^ 6 := by ring
    rw [hpow] at hp
    exact div_le_div_of_nonneg_right hp hm.le
  have h2 : (u / v) * (-R_1_x1) ≤ B * |R_1_x1| := by
    calc
      (u / v) * (-R_1_x1) ≤ (u / v) * |R_1_x1| :=
          mul_le_mul_of_nonneg_left (neg_le_abs R_1_x1) huv_nonneg
      _ ≤ B * |R_1_x1| := mul_le_mul_of_nonneg_right huv (abs_nonneg R_1_x1)
  have h3 : R_q0_x1 ≤ |R_q0_x1| := le_abs_self R_q0_x1
  linarith

/-- Explicit integer estimate in Liu Proposition 47.1 (`p. 550`):
from `B ≤ 2 * x ^ ε`, `√x ≤ m`, and both auxiliary remainders at `x1` bounded
by `x^(-2)`, deduce `R_q0_x ≤ (64 * φ + 3) * x^(-1/2 + 6*ε)`. -/
theorem proposition_47_1_integer_explicit {x ε φ B m R_q0_x R_q0_x1 R_1_x1 : ℝ}
    (hx : 1 ≤ x) (hε_pos : 0 < ε) (_hε_top : ε < 1 / 100)
    (hφ : 0 ≤ φ) (hB_nonneg : 0 ≤ B) (hB_le : B ≤ 2 * x ^ ε)
    (hm_le : Real.sqrt x ≤ m)
    (h1 : |R_q0_x1| ≤ x ^ (-2 : ℝ))
    (h2 : |R_1_x1| ≤ x ^ (-2 : ℝ))
    (hrem : R_q0_x ≤ φ * B ^ 6 / m + |R_q0_x1| + B * |R_1_x1|) :
    R_q0_x ≤ (64 * φ + 3) * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
  have hx_pos : 0 < x := by linarith
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.sqrt_pos.mpr hx_pos) hm_le
  have hexp_main : -(1 / 2 : ℝ) + 6 * ε = 6 * ε + (-(1 / 2 : ℝ)) := by ring
  have hB6 : B ^ 6 ≤ (2 * x ^ ε) ^ 6 := pow_le_pow_left₀ hB_nonneg hB_le 6
  have hx_eps_rpow : (x ^ ε) ^ 6 = x ^ (6 * ε) := by
    rw [← Real.rpow_natCast (x ^ ε) 6, ← Real.rpow_mul hx_pos.le]
    congr 1
    ring
  have hsqrt_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hterm1 : φ * B ^ 6 / m ≤ (64 * φ) * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
    have hnum : φ * B ^ 6 ≤ (64 * φ) * x ^ (6 * ε) := by
      have : (2 * x ^ ε) ^ 6 = 64 * (x ^ ε) ^ 6 := by ring
      rw [this, hx_eps_rpow] at hB6
      nlinarith
    have hdiv_m : φ * B ^ 6 / m ≤ (64 * φ) * x ^ (6 * ε) / x ^ (1 / 2 : ℝ) := by
      calc
        φ * B ^ 6 / m ≤ (64 * φ) * x ^ (6 * ε) / m :=
            div_le_div_of_nonneg_right hnum hm_pos.le
        _ ≤ (64 * φ) * x ^ (6 * ε) / Real.sqrt x :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hx_pos) hm_le
        _ = (64 * φ) * x ^ (6 * ε) / x ^ (1 / 2 : ℝ) := by rw [hsqrt_eq]
    have heq_rhs : (64 * φ) * x ^ (6 * ε) / x ^ (1 / 2 : ℝ) =
        (64 * φ) * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, mul_assoc, ← Real.rpow_add hx_pos]
      congr 2
      ring
    linarith
  have hle_exp1 : (-2 : ℝ) ≤ -(1 / 2 : ℝ) + 6 * ε := by linarith
  have hle_exp2 : (-2 : ℝ) + ε ≤ -(1 / 2 : ℝ) + 6 * ε := by linarith
  have hterm2 : |R_q0_x1| ≤ x ^ (-(1 / 2 : ℝ) + 6 * ε) :=
    h1.trans (Real.rpow_le_rpow_of_exponent_le hx hle_exp1)
  have hterm3 : B * |R_1_x1| ≤ 2 * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
    calc
      B * |R_1_x1| ≤ (2 * x ^ ε) * x ^ (-2 : ℝ) :=
          mul_le_mul hB_le h2 (abs_nonneg _) (by positivity)
      _ = 2 * (x ^ (-2 : ℝ) * x ^ ε) := by ring
      _ = 2 * x ^ ((-2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
      _ ≤ 2 * x ^ (-(1 / 2 : ℝ) + 6 * ε) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hle_exp2) (by norm_num)
  linarith

/-- Passing from integer cutoffs `n = ⌊y⌋` to real cutoffs `y ≥ 2` at the end
of Liu Proposition 47.1 (`p. 550`):
for `t ∈ (-1, 0)`, since `n ≥ y / 2`, we have `n^t ≤ 2 * y^t` and `y⁻¹ ≤ y^t`. -/
theorem real_cutoff_extension {y : ℝ} (hy : 2 ≤ y) {t C_int C_step R_y R_int : ℝ}
    (ht_lo : -1 < t) (ht_hi : t < 0)
    (hC_int : 0 ≤ C_int) (hC_step : 0 ≤ C_step)
    (h_int : R_int ≤ C_int * ((Nat.floor y : ℝ) ^ t))
    (h_diff : R_y - R_int ≤ C_step / y) :
    R_y ≤ (2 * C_int + C_step) * y ^ t := by
  have hy_pos : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  let n : ℝ := (Nat.floor y : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ n := by
    have hfl : 2 ≤ Nat.floor y := Nat.le_floor hy
    change (2 : ℝ) ≤ (Nat.floor y : ℝ)
    exact_mod_cast hfl
  have hn_pos : 0 < n := by linarith
  have hy_lt : y < n + 1 := Nat.lt_floor_add_one y
  have hn_ge_half : y / 2 ≤ n := by linarith
  have hy2_pos : 0 < y / 2 := by linarith
  have hnt_le : n ^ t ≤ (y / 2) ^ t := Real.rpow_le_rpow_of_nonpos hy2_pos hn_ge_half ht_hi.le
  have hy2_eq : (y / 2) ^ t = (2 : ℝ) ^ (-t) * y ^ t := by
    rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num),
      ← Real.rpow_neg_one 2, ← Real.rpow_mul (by norm_num), mul_comm (-1 : ℝ) t, mul_neg_one, mul_comm]
  have h2t : (2 : ℝ) ^ (-t) ≤ 2 := by
    calc
      (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hnt_bound : n ^ t ≤ 2 * y ^ t := by
    rw [hy2_eq] at hnt_le
    have hy_t_nonneg : 0 ≤ y ^ t := Real.rpow_nonneg hy_pos.le _
    exact hnt_le.trans (mul_le_mul_of_nonneg_right h2t hy_t_nonneg)
  have hinv_le : y⁻¹ ≤ y ^ t := by
    rw [← Real.rpow_neg_one y]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hR_int : R_int ≤ (2 * C_int) * y ^ t := by
    calc
      R_int ≤ C_int * n ^ t := h_int
      _ ≤ C_int * (2 * y ^ t) := mul_le_mul_of_nonneg_left hnt_bound hC_int
      _ = (2 * C_int) * y ^ t := by ring
  have hdiff_le : R_y - R_int ≤ C_step * y ^ t := by
    calc
      R_y - R_int ≤ C_step * y⁻¹ := by simpa [div_eq_mul_inv] using h_diff
      _ ≤ C_step * y ^ t := mul_le_mul_of_nonneg_left hinv_le hC_step
  linarith

end BaiyingLiu.CovolumeCancellation
