import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-!
Formal verification of Liu (arXiv:2611.38136v1) §§34.2.2, 40.2.3, and 44.1:
1. Local split/nonsplit single-step bounds < 1/3 at residue size q >= 4 (pp. 381-382, 479-480).
2. §44.1 parabolic index cancellation (p. 533).
3. §44.1 (GC1) -> (GC2) weighted-chain induction and non-inversion of k_{i,n} (p. 530).
4. Prop 44.1 determinant ratio eq. (102) (p. 534).
-/

noncomputable section
open scoped BigOperators

namespace LiuConductorU2Doubling

/-- Liu §40.2.3 (pp. 479-480): at a split place of residue field size `q ≥ 4`,
the single-step neighbor weight sum satisfies `2 * ((q^n - 1)/(q - 1)) / (q^n * √q) < 1/3`. -/
theorem liu_sec40_split_orbit_bound_lt_third
    {q : ℝ} (hq : 4 ≤ q) {n : ℕ} (_hn : 1 ≤ n) :
    2 * ((q ^ n - 1) / (q - 1)) / (q ^ n * Real.sqrt q) < 1 / 3 := by
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt q :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hden_pos : 0 < (q - 1) * (q ^ n * Real.sqrt q) :=
    mul_pos hq1_pos (mul_pos hqn_pos hsqrt_pos)
  have h_rewrite :
      2 * ((q ^ n - 1) / (q - 1)) / (q ^ n * Real.sqrt q) =
        (2 * (q ^ n - 1)) / ((q - 1) * (q ^ n * Real.sqrt q)) := by
    field_simp
  rw [h_rewrite, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
  have h6 : (6 : ℝ) ≤ (q - 1) * Real.sqrt q := by nlinarith
  nlinarith

/-- Liu §40.2.3 (pp. 479-480): at a nonsplit unramified place with `q ≥ 4`,
the single-step neighbor weight sum satisfies `((q^n - 1)/(q - 1)) / q^n < 1/3`. -/
theorem liu_sec40_nonsplit_orbit_bound_lt_third
    {q : ℝ} (hq : 4 ≤ q) {n : ℕ} (_hn : 1 ≤ n) :
    ((q ^ n - 1) / (q - 1)) / (q ^ n) < 1 / 3 := by
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
  have hden_pos : 0 < (q - 1) * q ^ n := mul_pos hq1_pos hqn_pos
  have h_rewrite :
      ((q ^ n - 1) / (q - 1)) / (q ^ n) = (q ^ n - 1) / ((q - 1) * q ^ n) := by
    field_simp
  rw [h_rewrite, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
  nlinarith

/-- Liu §34.2.2 (pp. 381-382): at doubling rank `d = 6r` (`d/2 = 3r`), `q ≥ 4`, `r ≥ 1`,
both split and nonsplit single-step neighbor sums lie strictly below `1/3`. -/
theorem liu_sec34_single_step_bound_lt_third
    {q : ℝ} (hq : 4 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    2 * ((q ^ r - 1) / (q - 1)) / (q ^ (3 * r)) < 1 / 3 ∧
      Real.sqrt q * ((q ^ r - 1) / (q - 1)) / (q ^ (3 * r)) < 1 / 3 := by
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hqr_pos : 0 < q ^ r := pow_pos hq_pos r
  have hq2r_pos : 0 < q ^ (2 * r) := pow_pos hq_pos (2 * r)
  have hq3r_pos : 0 < q ^ (3 * r) := pow_pos hq_pos (3 * r)
  have hq2r_ge : q ^ 2 ≤ q ^ (2 * r) := by
    have hq_ge1 : (1 : ℝ) ≤ q := by linarith
    exact pow_le_pow_right₀ hq_ge1 (by omega)
  have hq2_ge4q : 4 * q ≤ q ^ 2 := by nlinarith
  have hq2r_ge16 : (16 : ℝ) ≤ q ^ (2 * r) := by nlinarith
  have hq3r_eq : q ^ (3 * r) = q ^ (2 * r) * q ^ r := by
    rw [← pow_add]; congr 1; omega
  have hden_pos : 0 < (q - 1) * q ^ (3 * r) := mul_pos hq1_pos hq3r_pos
  have hsqrt_le : Real.sqrt q ≤ q := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  constructor
  · have h_rw :
        2 * ((q ^ r - 1) / (q - 1)) / (q ^ (3 * r)) =
          (2 * (q ^ r - 1)) / ((q - 1) * q ^ (3 * r)) := by
      field_simp
    rw [h_rw, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    rw [hq3r_eq]
    nlinarith [mul_pos hqr_pos hq2r_pos]
  · have h_rw :
        Real.sqrt q * ((q ^ r - 1) / (q - 1)) / (q ^ (3 * r)) =
          (Real.sqrt q * (q ^ r - 1)) / ((q - 1) * q ^ (3 * r)) := by
      field_simp
    rw [h_rw, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    rw [hq3r_eq]
    have h_left : 3 * (Real.sqrt q * (q ^ r - 1)) < 3 * q * q ^ r := by
      have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
      nlinarith
    have h_right : 3 * q * q ^ r ≤ (q - 1) * (q ^ (2 * r) * q ^ r) := by
      have h3q_le : 3 * q ≤ (q - 1) * q ^ (2 * r) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h3q_le (le_of_lt hqr_pos)]
    linarith

/-- Liu §44.1 (p. 533): exact finite-group parabolic index cancellation in the
chain-to-single Gram ratio, showing every `F_w` and `B_w` factor matches `F_w^m`. -/
theorem liu_sec44_1_parabolic_index_cancellation
    {K : Type*} [Field K]
    (q G0 G1 Gm Gt Fw Bw Pm : K)
    (hq : q ≠ 0) (hG0 : G0 ≠ 0) (hGm : Gm ≠ 0) (hGt : Gt ≠ 0)
    (r t m cm : ℕ)
    (hBw : Bw = q ^ (r * (r + t)))
    (hPm : Pm = G0 * Gt ^ m * q ^ (m * r * t + cm * t ^ 2))
    (hG1 : G1 = Gt * q ^ (r ^ 2 + 2 * r * t) * Fw) :
    (G0 * G1 ^ m / Gm) * (Gm / Pm) * q ^ (cm * t ^ 2) * (Bw ^ m)⁻¹ =
      (q ^ (m * r * t))⁻¹ * (q ^ (r * t) * Fw) ^ m := by
  rw [hBw, hPm, hG1]
  have hpow1 : (Gt * q ^ (r ^ 2 + 2 * r * t) * Fw) ^ m =
      Gt ^ m * q ^ (m * r ^ 2 + 2 * (m * r * t)) * Fw ^ m := by
    rw [mul_pow, mul_pow, ← pow_mul]
    congr 1
    congr 1
    congr 1
    ring
  have hpow2 : (q ^ (r * (r + t))) ^ m = q ^ (m * r ^ 2 + m * r * t) := by
    rw [← pow_mul]
    congr 1
    ring
  have hpow3 : (q ^ (r * t) * Fw) ^ m = q ^ (m * r * t) * Fw ^ m := by
    rw [mul_pow, ← pow_mul]
    congr 1
    congr 1
    ring
  have hpow_split :
      q ^ (m * r ^ 2 + 2 * (m * r * t)) =
        q ^ (m * r ^ 2 + m * r * t) * q ^ (m * r * t) := by
    rw [← pow_add]
    congr 1
    ring
  have hpow_pm :
      q ^ (m * r * t + cm * t ^ 2) = q ^ (m * r * t) * q ^ (cm * t ^ 2) := by
    rw [pow_add]
  rw [hpow1, hpow2, hpow3, hpow_split, hpow_pm]
  have hq1 : q ^ (m * r * t) ≠ 0 := pow_ne_zero _ hq
  have hq2 : q ^ (cm * t ^ 2) ≠ 0 := pow_ne_zero _ hq
  have hq3 : q ^ (m * r ^ 2 + m * r * t) ≠ 0 := pow_ne_zero _ hq
  have hGtm : Gt ^ m ≠ 0 := pow_ne_zero _ hGt
  field_simp

/-- Partial weighted chain `X_{i, n}` of length `n` on a 2D ladder of `K`-modules. -/
def partialChain
    {K : Type*} [CommRing K] {V : ℕ → ℕ → Type*}
    [∀ i n, AddCommGroup (V i n)] [∀ i n, Module K (V i n)]
    (a : ∀ i n, V i n →ₗ[K] V i (n + 1)) (w : ℕ → K)
    (i : ℕ) : (n : ℕ) → V i 0 →ₗ[K] V i n
  | 0 => LinearMap.id
  | n + 1 => (w n • a i n).comp (partialChain a w i n)

/-- Liu §44.1 (p. 530): inductive proof of `(GC2)` from `(GC1)` with scalar clearing
by `w 0 * w 1` (requiring no division by `k_{i,n}` or `w_k`). -/
theorem liu_sec44_1_gc1_gc2_chain_induction
    {K : Type*} [CommRing K] {V : ℕ → ℕ → Type*}
    [∀ i n, AddCommGroup (V i n)] [∀ i n, Module K (V i n)]
    (a : ∀ i n, V i n →ₗ[K] V i (n + 1))
    (d : ∀ i n, V i (n + 1) →ₗ[K] V (i + 1) n)
    (w : ℕ → K) (u : ℕ → K) (i : ℕ)
    (hgc1 : ∀ n, (w n • a (i + 1) n).comp (d i n) =
      (u n * w (n + 2)) • (d i (n + 1)).comp (a i (n + 1))) :
    ∀ n : ℕ,
      (w 0 * w 1) •
          ((partialChain a w (i + 1) n).comp ((d i 0).comp (a i 0))) =
        (w (n + 1) * ∏ s ∈ Finset.range n, u s) •
          ((d i n).comp (partialChain a w i (n + 1))) := by
  intro n
  induction n with
  | zero =>
      simp only [partialChain, Finset.range_zero, Finset.prod_empty, mul_one,
        LinearMap.id_comp, LinearMap.comp_id, LinearMap.comp_smul,
        smul_smul, zero_add]
      rw [mul_comm (w 0) (w 1)]
  | succ n ih =>
      calc
        (w 0 * w 1) •
            ((partialChain a w (i + 1) (n + 1)).comp ((d i 0).comp (a i 0)))
          = (w n • a (i + 1) n).comp
              ((w 0 * w 1) •
                ((partialChain a w (i + 1) n).comp ((d i 0).comp (a i 0)))) := by
              simp only [partialChain, LinearMap.comp_assoc, LinearMap.comp_smul]
        _ = (w n • a (i + 1) n).comp
              ((w (n + 1) * ∏ s ∈ Finset.range n, u s) •
                ((d i n).comp (partialChain a w i (n + 1)))) := by
              rw [ih]
        _ = (w (n + 1) * ∏ s ∈ Finset.range n, u s) •
              (((w n • a (i + 1) n).comp (d i n)).comp (partialChain a w i (n + 1))) := by
              simp only [LinearMap.comp_smul, LinearMap.comp_assoc]
        _ = (w (n + 1) * ∏ s ∈ Finset.range n, u s) •
              (((u n * w (n + 2)) • (d i (n + 1)).comp (a i (n + 1))).comp
                (partialChain a w i (n + 1))) := by
              rw [hgc1 n]
        _ = (w (n + 2) * ∏ s ∈ Finset.range (n + 1), u s) •
              ((d i (n + 1)).comp (partialChain a w i (n + 2))) := by
              rw [Finset.prod_range_succ]
              simp only [partialChain, LinearMap.smul_comp, LinearMap.comp_smul,
                LinearMap.comp_assoc, smul_smul]
              congr 1
              ring

/-- Non-inversion corollary of `(GC2)` (Liu p. 530): when `w 0 ≠ 0` and `w 1 ≠ 0`,
nonvanishing of `X_{i+1,n}(d_{i,0} a_{i,0} y)` forces `u_s ≠ 0` for every `s < n`
without inverting any `k_{i,n}`. -/
theorem liu_sec44_1_gc2_nonvanishing_forces_u_nonzero
    {K : Type*} [Field K] {V : ℕ → ℕ → Type*}
    [∀ i n, AddCommGroup (V i n)] [∀ i n, Module K (V i n)]
    (a : ∀ i n, V i n →ₗ[K] V i (n + 1))
    (d : ∀ i n, V i (n + 1) →ₗ[K] V (i + 1) n)
    (w : ℕ → K) (u : ℕ → K) (i n : ℕ) (y : V i 0)
    (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0)
    (hgc1 : ∀ k, (w k • a (i + 1) k).comp (d i k) =
      (u k * w (k + 2)) • (d i (k + 1)).comp (a i (k + 1)))
    (hne : partialChain a w (i + 1) n (d i 0 (a i 0 y)) ≠ 0) :
    ∀ s ∈ Finset.range n, u s ≠ 0 := by
  intro s hs hus
  have hgc2 := congrArg (fun f => f y) (liu_sec44_1_gc1_gc2_chain_induction a d w u i hgc1 n)
  have hprod0 : ∏ t ∈ Finset.range n, u t = 0 := Finset.prod_eq_zero hs hus
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hprod0, mul_zero,
    zero_smul, LinearMap.zero_apply] at hgc2
  have hw01 : w 0 * w 1 ≠ 0 := mul_ne_zero hw0 hw1
  have hz : partialChain a w (i + 1) n (d i 0 (a i 0 y)) = 0 := by
    calc
      partialChain a w (i + 1) n (d i 0 (a i 0 y))
        = (1 : K) • partialChain a w (i + 1) n (d i 0 (a i 0 y)) := (one_smul K _).symm
      _ = ((w 0 * w 1)⁻¹ * (w 0 * w 1)) • partialChain a w (i + 1) n (d i 0 (a i 0 y)) := by
          rw [inv_mul_cancel₀ hw01]
      _ = (w 0 * w 1)⁻¹ • ((w 0 * w 1) • partialChain a w (i + 1) n (d i 0 (a i 0 y))) :=
          mul_smul _ _ _
      _ = (w 0 * w 1)⁻¹ • (0 : V (i + 1) n) := by rw [hgc2]
      _ = 0 := smul_zero _
  exact hne hz

/-- Liu Proposition 44.1 eq. (102) (p. 534): exact chain determinant ratio `Z_1 / Z_ξ`
matching `det R_j(ξ) = det R_j^W(ξ)` across the single lifts `j = 1..m`. -/
theorem liu_sec44_1_prop44_1_det_ratio
    {K : Type*} [Field K]
    (Zxi Z1 Wxi C cQxi cQ1 prodDetR prodDetRW prodCj prodZjxi prodZj1 : K)
    (D m : ℕ)
    (_hZxi_pos : Zxi ≠ 0) (_hprodZjxi : prodZjxi ≠ 0)
    (hC : C ≠ 0) (hcQxi : cQxi ≠ 0) (hcQ1 : cQ1 ≠ 0)
    (hWxi : Wxi ≠ 0) (hprodCj : prodCj ≠ 0) (hdet : prodDetR = prodDetRW)
    (hdet_nz : prodDetRW ≠ 0)
    (hZxi_eq : Zxi = C ^ D * Wxi ^ D * cQxi ^ (m * D) * prodDetR)
    (hZ1_eq : Z1 = C ^ D * (1 : K) ^ D * cQ1 ^ (m * D) * prodDetR)
    (hprodZjxi_eq : prodZjxi = prodCj ^ D * cQxi ^ (m * D) * prodDetRW)
    (hprodZj1_eq : prodZj1 = prodCj ^ D * cQ1 ^ (m * D) * prodDetRW) :
    Z1 / Zxi = (Wxi ^ D)⁻¹ * (prodZj1 / prodZjxi) := by
  rw [hZ1_eq, hZxi_eq, hprodZj1_eq, hprodZjxi_eq, hdet]
  have hCD : C ^ D ≠ 0 := pow_ne_zero D hC
  have hWxiD : Wxi ^ D ≠ 0 := pow_ne_zero D hWxi
  have hcQxiMD : cQxi ^ (m * D) ≠ 0 := pow_ne_zero (m * D) hcQxi
  have hcQ1MD : cQ1 ^ (m * D) ≠ 0 := pow_ne_zero (m * D) hcQ1
  have hpCD : prodCj ^ D ≠ 0 := pow_ne_zero D hprodCj
  field_simp
  simp

end LiuConductorU2Doubling

#print axioms LiuConductorU2Doubling.liu_sec40_split_orbit_bound_lt_third
#print axioms LiuConductorU2Doubling.liu_sec40_nonsplit_orbit_bound_lt_third
#print axioms LiuConductorU2Doubling.liu_sec34_single_step_bound_lt_third
#print axioms LiuConductorU2Doubling.liu_sec44_1_parabolic_index_cancellation
#print axioms LiuConductorU2Doubling.liu_sec44_1_gc1_gc2_chain_induction
#print axioms LiuConductorU2Doubling.liu_sec44_1_gc2_nonvanishing_forces_u_nonzero
#print axioms LiuConductorU2Doubling.liu_sec44_1_prop44_1_det_ratio
