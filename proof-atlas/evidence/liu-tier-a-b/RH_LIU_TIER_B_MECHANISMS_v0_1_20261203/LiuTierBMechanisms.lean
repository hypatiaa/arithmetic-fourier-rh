import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import LiuCompletionSupport
import LiuClearingMatrix

/-!
# Tier B Formal Reductions for Liu Parts II–V

Six Lean 4.35.0 theorems reducing Tier B items (1)–(3) and the Gram-pairing
probe-separation criterion down to Liu's concrete automorphic/period inputs:
1. `§20.3.3` Hecke-product normalized colength bound (`hecke_product_colength_bound`)
2. `Prop 22.1` Submodule integral column clearing via ambient Smith coordinates
   (`clear_submodule_via_ambient_smith`)
3. `§38.3` Exact-support RT1 two-sided period-ratio valuation bounds (`rt1_period_ratio_bounds`)
4. `§44.1` First-arrow injectivity from `‖V - I‖ ≤ 1/2` (`first_arrow_injective_of_perturbation`)
5. `§44.1` `(GC1) ⇒ (GC2)` zero-kernel induction without dividing by `u`, forcing `u i s ≠ 0`
   (`gc2_from_gc1_and_nonzero_u`)
6. `GramPairing` exact separation equivalence and displacement certificate
   (`gram_pairing_separation_iff`)
-/

open scoped BigOperators Matrix

namespace LiuTierBMechanisms

/-- §20.3.3 (pp. 243): length additivity across the Hecke product `Y_Λ`
gives the normalized colength bound `d_X * (f * a * B^2 / p)` from
`∑ λ ∈ Λ, A λ ≤ a * f`, `|Λ| ≤ f`, `j_p ≤ 2*m*f*a/p + 1`, and the
parameter inequality `14*f*a + p/m ≤ f*a*B^2`. -/
theorem hecke_product_colength_bound
    {ι : Type*} (Λ : Finset ι) (A : ι → ℝ)
    {dX m f a p jp B : ℝ}
    (hdX : 0 ≤ dX) (hm : 0 < m) (hf : 0 < f) (hp : 0 < p) (hjp0 : 0 ≤ jp)
    (hAsum : ∑ l ∈ Λ, A l ≤ a * f)
    (hcard : (Λ.card : ℝ) ≤ f)
    (hjp : jp ≤ 2 * m * f * a / p + 1)
    (hparam : 14 * f * a + p / m ≤ f * a * B ^ 2) :
    dX * m * (∑ l ∈ Λ, (12 * A l / (m * p) + jp / (m ^ 2 * f))) ≤
        dX * (14 * f * a / p + 1 / m) ∧
      dX * (14 * f * a / p + 1 / m) ≤ dX * (f * a * B ^ 2 / p) := by
  have hmne : m ≠ 0 := hm.ne'
  have hfne : f ≠ 0 := hf.ne'
  have hpne : p ≠ 0 := hp.ne'
  have hsum_eq :
      m * (∑ l ∈ Λ, (12 * A l / (m * p) + jp / (m ^ 2 * f))) =
        12 * (∑ l ∈ Λ, A l) / p + (Λ.card : ℝ) * jp / (m * f) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    congr 1
    · rw [Finset.mul_sum]
      calc
        ∑ l ∈ Λ, m * (12 * A l / (m * p)) = ∑ l ∈ Λ, (12 * A l) / p := by
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp [hmne, hpne]
        _ = 12 * (∑ l ∈ Λ, A l) / p := by
          rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
    · field_simp [hmne, hfne]
  have hterm1 : 12 * (∑ l ∈ Λ, A l) / p ≤ 12 * (a * f) / p :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAsum (by norm_num)) hp.le
  have hterm2 : (Λ.card : ℝ) * jp / (m * f) ≤ (f * (2 * m * f * a / p + 1)) / (m * f) := by
    refine div_le_div_of_nonneg_right ?_ (mul_pos hm hf).le
    exact mul_le_mul hcard hjp hjp0 hf.le
  have inner_le : m * (∑ l ∈ Λ, (12 * A l / (m * p) + jp / (m ^ 2 * f))) ≤
      14 * f * a / p + 1 / m := by
    calc
      m * (∑ l ∈ Λ, (12 * A l / (m * p) + jp / (m ^ 2 * f)))
          = 12 * (∑ l ∈ Λ, A l) / p + (Λ.card : ℝ) * jp / (m * f) := hsum_eq
      _ ≤ 12 * (a * f) / p + (f * (2 * m * f * a / p + 1)) / (m * f) :=
          add_le_add hterm1 hterm2
      _ = 14 * f * a / p + 1 / m := by
          field_simp [hmne, hfne, hpne]
          ring
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left inner_le hdX
  · refine mul_le_mul_of_nonneg_left ?_ hdX
    have hdiv : (14 * f * a + p / m) / p ≤ (f * a * B ^ 2) / p :=
      div_le_div_of_nonneg_right hparam hp.le
    have hlhs : (14 * f * a + p / m) / p = 14 * f * a / p + 1 / m := by
      field_simp [hmne, hpne]
    exact hlhs ▸ hdiv

/-- Prop 22.1 (pp. 265): apply valuation-ring integral column operations from
`LiuCompletion.clear_finite_rows` in ambient Smith coordinates `e` while preserving
membership of every cleared column in the characteristic-zero kernel submodule `S`. -/
theorem clear_submodule_via_ambient_smith
    {R I J M : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup M] [Module R M]
    (e : Module.Basis I R M) (S : Submodule R M)
    (d : I → R) (hd : ∀ i, d i ≠ 0)
    (y : J → M) (hyS : ∀ j, y j ∈ S) :
    ∃ C : Matrix J J R, C.det ≠ 0 ∧ C.det ∣ (∏ i : I, d i) ∧
      (∀ k, (∑ j : J, C j k • y j) ∈ S) ∧
      (∀ i k, d i ∣ e.repr (∑ j : J, C j k • y j) i) := by
  let A : Matrix I J R := Matrix.of (fun i j => e.repr (y j) i)
  obtain ⟨C, hdet, hdvd, hclear⟩ :=
    LiuCompletion.clear_finite_rows A (Finset.univ : Finset I) d (fun i _ => hd i)
  refine ⟨C, hdet, hdvd, ?_, ?_⟩
  · intro k
    exact S.sum_mem fun j _ => S.smul_mem (C j k) (hyS j)
  · intro i k
    have heq : e.repr (∑ j : J, C j k • y j) i = (A * C) i k := by
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [heq]
    exact hclear i (Finset.mem_univ i) k

/-- §38.3 `(RT1)` (pp. 452–453): two-sided period-ratio valuation bounds from
the exact-support rationality identity `(d_z : ℝ) * vR = vFQ - vF0`, norm tests,
`q_{w*} - 1 ∣ A_aut`, and integrality `0 ≤ vFQ`. -/
theorem rt1_period_ratio_bounds
    {dz vR vFQ vF0 vq vA r f : ℝ} {l : ℕ}
    (hdz_ge : 1 ≤ dz)
    (hExact : dz * vR = vFQ - vF0)
    (hNorm : vFQ ≤ vF0 + 4 * vq + (1 / 2 : ℝ) ^ l)
    (hFQ : 0 ≤ vFQ) (hvq0 : 0 ≤ vq) (hvqA : vq ≤ vA)
    (hr : 1 ≤ r) (hf : 1 ≤ f) :
    -vF0 / dz ≤ vR ∧
      vR ≤ (4 * vq + (1 / 2 : ℝ) ^ l) / dz ∧
      vR ≤ (4 * f + 3) * r * vA + (1 / 2 : ℝ) ^ l := by
  have hdz : 0 < dz := lt_of_lt_of_le zero_lt_one hdz_ge
  have hv1 : -vF0 ≤ vR * dz := by linarith only [hExact, hFQ]
  have hv2 : vR * dz ≤ 4 * vq + (1 / 2 : ℝ) ^ l := by linarith only [hExact, hNorm]
  have hnum0 : 0 ≤ 4 * vq + (1 / 2 : ℝ) ^ l := by positivity
  have hv2_div : vR ≤ (4 * vq + (1 / 2 : ℝ) ^ l) / dz := (le_div_iff₀ hdz).mpr hv2
  have hv3 : vR ≤ 4 * vq + (1 / 2 : ℝ) ^ l :=
    hv2_div.trans (div_le_self hnum0 hdz_ge)
  have h4fr : 4 ≤ (4 * f + 3) * r := by nlinarith only [hr, hf]
  have hvA0 : 0 ≤ vA := hvq0.trans hvqA
  have hv4q : 4 * vq ≤ (4 * f + 3) * r * vA :=
    (mul_le_mul_of_nonneg_left hvqA (by norm_num)).trans
      (mul_le_mul_of_nonneg_right h4fr hvA0)
  exact ⟨(div_le_iff₀ hdz).mpr hv1, hv2_div, hv3.trans (by linarith only [hv4q])⟩

/-- §44.1 (pp. 530): first-source perturbation bound `‖V y - y‖ ≤ 1/2 * ‖y‖`
yields injectivity of `V`, hence injectivity of `A` via `w₀ ⟪Ax, Ay⟫ = c ⟪x, Vy⟫`
and of `B` via `⟪x, By⟫ = ⟪Ax, Ay⟫`. -/
theorem first_arrow_injective_of_perturbation
    {W W' : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    (A : W →ₗ[ℂ] W') (V : W →ₗ[ℂ] W) (B : W →ₗ[ℂ] W)
    {w₀ c : ℂ} (hc : c ≠ 0)
    (hGram : ∀ x y : W, w₀ * inner ℂ (A x) (A y) = c * inner ℂ x (V y))
    (hV : ∀ y : W, ‖V y - y‖ ≤ (1 / 2 : ℝ) * ‖y‖)
    (hB : ∀ x y : W, inner ℂ x (B y) = inner ℂ (A x) (A y)) :
    Function.Injective V ∧ Function.Injective A ∧ Function.Injective B := by
  have hinjV : Function.Injective V := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hnorm : ‖y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
      have hsub := hV y
      rw [hy, zero_sub, norm_neg] at hsub
      exact hsub
    have h0 : ‖y‖ ≤ 0 := by linarith only [hnorm]
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg y))
  have hinjA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hzero : inner ℂ (V y) (V y) = 0 := by
      have hg := hGram (V y) y
      rw [hy, inner_zero_right, mul_zero] at hg
      exact (mul_eq_zero.mp hg.symm).resolve_left hc
    exact hinjV ((inner_self_eq_zero.mp hzero).trans (map_zero V).symm)
  have hinjB : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hAA : inner ℂ (A y) (A y) = 0 := by
      have hb := hB y y
      rw [hy, inner_zero_right] at hb
      exact hb.symm
    exact hinjA ((inner_self_eq_zero.mp hAA).trans (map_zero A).symm)
  exact ⟨hinjV, hinjA, hinjB⟩

private noncomputable def weightedChain
    {K : Type*} [Field K]
    (V : ℕ → ℕ → Type*) [∀ i n, AddCommGroup (V i n)] [∀ i n, Module K (V i n)]
    (w : ℕ → K)
    (a : ∀ i n, V i n →ₗ[K] V i (n + 1)) :
    ∀ i n, V i 0 →ₗ[K] V i n
  | _, 0 => LinearMap.id
  | i, n + 1 => w n • ((a i n).comp (weightedChain V w a i n))

/-- §44.1 `(GC1) ⇒ (GC2)` (pp. 530): without ever dividing by `u`,
prove `(GC2)` by induction on `n`, deduce injectivity of every weighted chain `X_{i,n}`
via `LiuCompletion.chain_zero_kernel_of_return`, and deduce `u_{i,s} ≠ 0` whenever
the fixed-level space is nontrivial. -/
theorem gc2_from_gc1_and_nonzero_u
    {K : Type*} [Field K]
    (V : ℕ → ℕ → Type*) [∀ i n, AddCommGroup (V i n)] [∀ i n, Module K (V i n)]
    (w : ℕ → K) (hw : ∀ k, w k ≠ 0)
    (a : ∀ i n, V i n →ₗ[K] V i (n + 1))
    (d : ∀ i n, V i (n + 1) →ₗ[K] V (i + 1) n)
    (u : ℕ → ℕ → K)
    (hGC1 : ∀ i n,
      w n • ((a (i + 1) n).comp (d i n)) =
        (u i n * w (n + 2)) • ((d i (n + 1)).comp (a i (n + 1))))
    (hRetInj : ∀ i, Function.Injective ((d i 0).comp (a i 0))) :
    let X := weightedChain V w a
    (∀ i n,
      (w 0 * w 1) • ((X (i + 1) n).comp ((d i 0).comp (a i 0))) =
        (w (n + 1) * ∏ s ∈ Finset.range n, u i s) •
          ((d i n).comp (X i (n + 1)))) ∧
      (∀ i n, Function.Injective (X i n)) ∧
      (∀ i s, (∃ v : V i 0, v ≠ 0) → u i s ≠ 0) := by
  intro X
  have hX0 : ∀ j x, X j 0 x = x := fun _ _ => rfl
  have hXs : ∀ j k x, X j (k + 1) x = w k • a j k (X j k x) := fun _ _ _ => rfl
  have hGC2 : ∀ i n,
      (w 0 * w 1) • ((X (i + 1) n).comp ((d i 0).comp (a i 0))) =
        (w (n + 1) * ∏ s ∈ Finset.range n, u i s) •
          ((d i n).comp (X i (n + 1))) := by
    intro i n
    induction n with
    | zero =>
      ext v
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, Finset.range_zero, Finset.prod_empty,
        mul_one, hX0, hXs]
      rw [map_smul, smul_smul, mul_comm (w 1) (w 0)]
    | succ n ih =>
      ext v
      have ih_v :
          (w 0 * w 1) • X (i + 1) n (d i 0 (a i 0 v)) =
            (w (n + 1) * ∏ s ∈ Finset.range n, u i s) • d i n (X i (n + 1) v) := by
        simpa only [LinearMap.smul_apply, LinearMap.comp_apply] using LinearMap.congr_fun ih v
      have hgc1_v :
          w n • a (i + 1) n (d i n (X i (n + 1) v)) =
            (u i n * w (n + 2)) • d i (n + 1) (a i (n + 1) (X i (n + 1) v)) := by
        simpa only [LinearMap.smul_apply, LinearMap.comp_apply] using
          LinearMap.congr_fun (hGC1 i n) (X i (n + 1) v)
      simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      rw [hXs (i + 1) n, hXs i (n + 1)]
      calc
        (w 0 * w 1) • w n • a (i + 1) n (X (i + 1) n (d i 0 (a i 0 v)))
            = w n • a (i + 1) n ((w 0 * w 1) • X (i + 1) n (d i 0 (a i 0 v))) := by
                rw [map_smul, smul_smul, smul_smul]
                congr 1
                ring
        _ = w n • a (i + 1) n
              ((w (n + 1) * ∏ s ∈ Finset.range n, u i s) • d i n (X i (n + 1) v)) := by
                rw [ih_v]
        _ = (w (n + 1) * ∏ s ∈ Finset.range n, u i s) •
              (w n • a (i + 1) n (d i n (X i (n + 1) v))) := by
                rw [map_smul, smul_smul, smul_smul]
                congr 1
                ring
        _ = (w (n + 1) * ∏ s ∈ Finset.range n, u i s) •
              ((u i n * w (n + 2)) • d i (n + 1) (a i (n + 1) (X i (n + 1) v))) := by
                rw [hgc1_v]
        _ = (w (n + 2) * ∏ s ∈ Finset.range (n + 1), u i s) •
              d i (n + 1) (w (n + 1) • a i (n + 1) (X i (n + 1) v)) := by
                rw [map_smul, Finset.prod_range_succ, smul_smul, smul_smul]
                congr 1
                ring
  have hChainInj : ∀ i n, Function.Injective (X i n) := by
    have hZero := LiuCompletion.chain_zero_kernel_of_return
      Nat.succ (fun i => V i 0) (fun n i => V i n)
      (fun i v => d i 0 (a i 0 v))
      (fun n i v => X i n v)
      (fun i v hv => (injective_iff_map_eq_zero _).mp (hRetInj i) v hv)
      (fun i v hv => by simpa [X, weightedChain] using hv)
      (fun n i v hv => by
        have hstep := congrArg (fun f => f v) (hGC2 i n)
        simp only [LinearMap.smul_apply, LinearMap.comp_apply] at hstep
        rw [hv, map_zero, smul_zero] at hstep
        have hw01 : w 0 * w 1 ≠ 0 := mul_ne_zero (hw 0) (hw 1)
        exact smul_eq_zero_iff_right hw01 |>.mp hstep)
    intro i n
    exact (injective_iff_map_eq_zero _).mpr fun v hv => hZero n i v hv
  refine ⟨hGC2, hChainInj, ?_⟩
  intro i s ⟨v, hv⟩
  by_contra hus
  have hprod0 : (∏ k ∈ Finset.range (s + 1), u i k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self s)) hus
  have heq := congrArg (fun f => f v) (hGC2 i (s + 1))
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hprod0, mul_zero, zero_smul] at heq
  have hw01 : w 0 * w 1 ≠ 0 := mul_ne_zero (hw 0) (hw 1)
  have hzero1 : X (i + 1) (s + 1) (d i 0 (a i 0 v)) = 0 :=
    (smul_eq_zero_iff_right hw01).mp heq
  have hzero2 : d i 0 (a i 0 v) = 0 :=
    (injective_iff_map_eq_zero _).mp (hChainInj (i + 1) (s + 1)) _ hzero1
  have hzero3 : v = 0 :=
    (injective_iff_map_eq_zero _).mp (hRetInj i) _ hzero2
  exact hv hzero3

/-- Exact `GramPairing` separation equivalence and displacement certificate:
probes `P` separate admissible displacements `S` iff `S` intersects the
probe kernel trivially, which certifies `Y = F` whenever `Y - F ∈ S` and the
pairing defect vanishes. -/
theorem gram_pairing_separation_iff
    {K V₁ V₂ : Type*} [AddCommGroup K] [AddCommGroup V₂]
    (pairing : V₁ → V₂ → K)
    (hsub : ∀ p x y, pairing p (x - y) = pairing p x - pairing p y)
    (S : Set V₂) (P : Set V₁) :
    ((∀ d ∈ S, (∀ p ∈ P, pairing p d = 0) → d = 0) ↔
      S ∩ {d | ∀ p ∈ P, pairing p d = 0} ⊆ ({0} : Set V₂)) ∧
      ((∀ d ∈ S, (∀ p ∈ P, pairing p d = 0) → d = 0) →
        ∀ F Y : V₂, Y - F ∈ S → (∀ p ∈ P, pairing p Y = pairing p F) → Y = F) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h d hd
      exact Set.mem_singleton_iff.mpr (h d hd.1 hd.2)
    · intro hsubSet d hdS hdP
      exact Set.mem_singleton_iff.mp (hsubSet ⟨hdS, hdP⟩)
  · intro hsep F Y hYF hpair
    have hdiff0 : ∀ p ∈ P, pairing p (Y - F) = 0 := by
      intro p hp
      rw [hsub, hpair p hp, sub_self]
    exact sub_eq_zero.mp (hsep (Y - F) hYF hdiff0)

end LiuTierBMechanisms
