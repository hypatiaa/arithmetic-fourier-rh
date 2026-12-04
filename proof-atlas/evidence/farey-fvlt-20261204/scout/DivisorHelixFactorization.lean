import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# FVLT §9.7x Divisor Helix Factorization Bridge

Formalizes Sol's Deliverable 1 from `FVLT_MOBIUS_BETTI_AUDIT_20261204/REPORT.md`:
1. Identifies the raw multi-prime embedding inputs `(n, e)` of `FVLTKernelDefinitionsV1.lean`
   with the canonical sorted prime factorization of `N` and any divisor `d ∣ N`
   (`p₀ < p₁ < ... < p_{m-1}`, `n_i = a_i + 1`, `e_i = v_{p_i}(d)`).
2. Proves that the `z`-coordinate of the §9.7 realization equals the weighted height
   `∑ i, e_i / (a_i + 1)`, separated from the arithmetic grade `Ω(d) = ∑ i, e_i`.
3. Proves single-prime Hasse cover displacement: moving `d₀ → d₀ * p_j` leaves every prime
   slot `i ≠ j` invariant, increments weighted height by `1 / (a_j + 1)`, and increments `Ω` by `1`.
4. Proves that every constant-multiplicity atom (`a_i = a`, `m ≥ 2`) has zero horizontal
   apex defect (`horizontalApex N = (0, 0)`), and exhibits `N = 30` and `N = 900` as an
   explicit witness that closure / zero apex defect alone cannot distinguish `μ(30) = -1`
   from `μ(900) = 0`.
-/

namespace FVLT.DivisorHelix

open scoped BigOperators

/-- Canonical sorted prime list `p₀ < p₁ < ... < p_{m-1}` dividing `N`. -/
noncomputable def sortedPrimes (N : ℕ) : List ℕ :=
  N.primeFactors.sort (· ≤ ·)

/-- Multiplicities tuple `(v_{p₀}(n), ..., v_{p_{m-1}}(n))` matching `FVLTKernelDefinitionsV1.signature`. -/
noncomputable def signature (n : ℕ) : List ℕ :=
  (sortedPrimes n).map n.factorization

/-- Raw shifted, prime-seated multi-prime embedding matching `FVLTKernelDefinitionsV1.embed`. -/
noncomputable def embed (w : ℝ) (m : ℕ) (n e : Fin m → ℕ) : ℝ × ℝ × ℝ :=
  ∑ i : Fin m, (1 / (n i : ℝ)) •
    (Real.cos (w * (2 * Real.pi * e i / n i) + 2 * Real.pi * i / m) - Real.cos (2 * Real.pi * i / m),
     Real.sin (w * (2 * Real.pi * e i / n i) + 2 * Real.pi * i / m) - Real.sin (2 * Real.pi * i / m),
     (e i : ℝ))

/-- Chain lengths `n_i = v_{p_i}(N) + 1` along each canonical prime axis of `N`. -/
noncomputable def chainLen (N : ℕ) (i : Fin (sortedPrimes N).length) : ℕ :=
  N.factorization ((sortedPrimes N)[i]) + 1

/-- Exponent vector `e_i = v_{p_i}(d)` of `d` along the canonical prime axes of `N`. -/
noncomputable def expVec (N d : ℕ) (i : Fin (sortedPrimes N).length) : ℕ :=
  d.factorization ((sortedPrimes N)[i])

/-- §9.7 realization `P(d)` in `ℝ³` for `d ∣ N`. -/
noncomputable def P97 (N d : ℕ) : ℝ × ℝ × ℝ :=
  embed 1 (sortedPrimes N).length (chainLen N) (expVec N d)

/-- Weighted spatial height `∑ i, e_i / n_i`. -/
noncomputable def weightedHeight (N d : ℕ) : ℝ :=
  ∑ i : Fin (sortedPrimes N).length, (expVec N d i : ℝ) / (chainLen N i : ℝ)

/-- Total prime-exponent grade `Ω(d)` accumulated across the prime axes of `N`. -/
noncomputable def omegaOnAxes (N d : ℕ) : ℕ :=
  ∑ i : Fin (sortedPrimes N).length, expVec N d i

/-- Horizontal `(x, y)` displacement of the top node `d = N`. -/
noncomputable def horizontalApex (N : ℕ) : ℝ × ℝ :=
  ((P97 N N).1, (P97 N N).2.1)

lemma sortedPrimes_nodup (N : ℕ) : (sortedPrimes N).Nodup :=
  Finset.sort_nodup N.primeFactors (· ≤ ·)

lemma sortedPrimes_pairwise_lt (N : ℕ) : (sortedPrimes N).Pairwise (· < ·) := by
  have hle : (sortedPrimes N).Pairwise (· ≤ ·) := Finset.pairwise_sort N.primeFactors (· ≤ ·)
  have hnd : (sortedPrimes N).Nodup := sortedPrimes_nodup N
  exact (hle.and hnd).imp fun ⟨ha, hb⟩ => lt_of_le_of_ne ha hb

lemma sortedPrimes_mem_iff (N p : ℕ) : p ∈ sortedPrimes N ↔ p ∈ N.primeFactors :=
  Finset.mem_sort (· ≤ ·)

lemma sortedPrimes_prime_of_mem {N p : ℕ} (hp : p ∈ sortedPrimes N) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactors ((sortedPrimes_mem_iff N p).mp hp)

lemma chainLen_pos (N : ℕ) (i : Fin (sortedPrimes N).length) : 0 < chainLen N i := by
  unfold chainLen
  omega

lemma expVec_dvd_le {N d : ℕ} (hN : N ≠ 0) (hd : d ∣ N) (i : Fin (sortedPrimes N).length) :
    expVec N d i ≤ N.factorization ((sortedPrimes N)[i]) := by
  exact (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN hd) hN).2 hd _

lemma expVec_lt_chainLen {N d : ℕ} (hN : N ≠ 0) (hd : d ∣ N)
    (i : Fin (sortedPrimes N).length) :
    expVec N d i < chainLen N i := by
  have hle := expVec_dvd_le hN hd i
  unfold chainLen
  omega

lemma embed_z_eq (w : ℝ) (m : ℕ) (n e : Fin m → ℕ) :
    (embed w m n e).2.2 = ∑ i : Fin m, (e i : ℝ) / (n i : ℝ) := by
  unfold embed
  simp [Prod.snd_sum, div_eq_inv_mul]

/-- The spatial `z`-coordinate of `P97 N d` equals the exact weighted height `∑ e_i / (a_i + 1)`. -/
theorem P97_z_eq_weightedHeight (N d : ℕ) :
    (P97 N d).2.2 = weightedHeight N d := by
  simpa [P97, weightedHeight] using embed_z_eq 1 (sortedPrimes N).length (chainLen N) (expVec N d)

lemma sum_fin_list_map {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    exact congrArg (f a + ·) ih

/-- Direct equality for `omegaOnAxes` over `N.primeFactors`. -/
theorem omegaOnAxes_eq_finset_sum_N (N d : ℕ) :
    omegaOnAxes N d = ∑ p ∈ N.primeFactors, d.factorization p := by
  unfold omegaOnAxes expVec
  rw [sum_fin_list_map (sortedPrimes N) (fun p => d.factorization p),
    ← List.sum_toFinset _ (sortedPrimes_nodup N)]
  congr 1
  ext p
  simp [sortedPrimes_mem_iff]

/-- Along any `d ∣ N`, `omegaOnAxes N d` equals `∑ p ∈ d.primeFactors, d.factorization p = Ω(d)`. -/
theorem omegaOnAxes_eq_primeFactors_sum {N d : ℕ} (hN : N ≠ 0) (hd : d ∣ N) :
    omegaOnAxes N d = ∑ p ∈ d.primeFactors, d.factorization p := by
  rw [omegaOnAxes_eq_finset_sum_N]
  refine (Finset.sum_subset (Nat.primeFactors_mono hd hN) ?_).symm
  intro p _ hpnot
  exact Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot)

/-- Single-prime Hasse cover displacement: multiplying `d₀` by the `j`-th prime axis leaves all
other summands of `P97` unchanged, shifts the height by `1 / chainLen N j`, and increments `Ω` by `1`. -/
theorem hasse_cover_step {N d₀ : ℕ} (hd0 : d₀ ≠ 0)
    (j : Fin (sortedPrimes N).length) :
    let p := (sortedPrimes N)[j]
    (∀ i : Fin (sortedPrimes N).length,
      expVec N (d₀ * p) i = expVec N d₀ i + (if i = j then 1 else 0)) ∧
    omegaOnAxes N (d₀ * p) = omegaOnAxes N d₀ + 1 ∧
    weightedHeight N (d₀ * p) = weightedHeight N d₀ + 1 / (chainLen N j : ℝ) ∧
    (P97 N (d₀ * p) - P97 N d₀ =
      ((1 / (chainLen N j : ℝ)) •
        (Real.cos (1 * (2 * Real.pi * (expVec N d₀ j + 1 : ℕ) / chainLen N j) +
            2 * Real.pi * j / (sortedPrimes N).length) -
            Real.cos (2 * Real.pi * j / (sortedPrimes N).length),
         Real.sin (1 * (2 * Real.pi * (expVec N d₀ j + 1 : ℕ) / chainLen N j) +
            2 * Real.pi * j / (sortedPrimes N).length) -
            Real.sin (2 * Real.pi * j / (sortedPrimes N).length),
         ((expVec N d₀ j + 1 : ℕ) : ℝ))) -
      ((1 / (chainLen N j : ℝ)) •
        (Real.cos (1 * (2 * Real.pi * expVec N d₀ j / chainLen N j) +
            2 * Real.pi * j / (sortedPrimes N).length) -
            Real.cos (2 * Real.pi * j / (sortedPrimes N).length),
         Real.sin (1 * (2 * Real.pi * expVec N d₀ j / chainLen N j) +
            2 * Real.pi * j / (sortedPrimes N).length) -
            Real.sin (2 * Real.pi * j / (sortedPrimes N).length),
         (expVec N d₀ j : ℝ)))) := by
  intro p
  have hp_mem : p ∈ sortedPrimes N := List.getElem_mem j.isLt
  have hp_prime : Nat.Prime p := sortedPrimes_prime_of_mem hp_mem
  have hexp : ∀ i : Fin (sortedPrimes N).length,
      expVec N (d₀ * p) i = expVec N d₀ i + (if i = j then 1 else 0) := by
    intro i
    unfold expVec
    rw [Nat.factorization_mul hd0 hp_prime.ne_zero, Finsupp.coe_add, Pi.add_apply,
      hp_prime.factorization, Finsupp.single_apply]
    have hnd : (sortedPrimes N).Nodup := sortedPrimes_nodup N
    by_cases hij : i = j
    · subst hij
      dsimp [p]
      simp
    · have hne : p ≠ (sortedPrimes N)[i] := by
        intro heq
        exact hij (Fin.ext (hnd.getElem_inj_iff.mp heq.symm))
      dsimp [p] at hne ⊢
      simp [hij, hne]
  refine ⟨hexp, ?_, ?_, ?_⟩
  · unfold omegaOnAxes
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · unfold weightedHeight
    have hterm : ∀ i : Fin (sortedPrimes N).length,
        ((expVec N (d₀ * p) i : ℕ) : ℝ) / (chainLen N i : ℝ) =
          (expVec N d₀ i : ℝ) / (chainLen N i : ℝ) +
            (if i = j then 1 / (chainLen N j : ℝ) else 0) := by
      intro i
      rw [hexp i]
      by_cases hij : i = j
      · subst hij; push_cast; simp; ring
      · simp [hij]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · unfold P97 embed
    rw [← Finset.sum_sub_distrib]
    have hdiff : ∀ i : Fin (sortedPrimes N).length,
        ((1 / (chainLen N i : ℝ)) •
          (Real.cos (1 * (2 * Real.pi * expVec N (d₀ * p) i / chainLen N i) +
              2 * Real.pi * i / (sortedPrimes N).length) -
              Real.cos (2 * Real.pi * i / (sortedPrimes N).length),
           Real.sin (1 * (2 * Real.pi * expVec N (d₀ * p) i / chainLen N i) +
              2 * Real.pi * i / (sortedPrimes N).length) -
              Real.sin (2 * Real.pi * i / (sortedPrimes N).length),
           (expVec N (d₀ * p) i : ℝ))) -
        ((1 / (chainLen N i : ℝ)) •
          (Real.cos (1 * (2 * Real.pi * expVec N d₀ i / chainLen N i) +
              2 * Real.pi * i / (sortedPrimes N).length) -
              Real.cos (2 * Real.pi * i / (sortedPrimes N).length),
           Real.sin (1 * (2 * Real.pi * expVec N d₀ i / chainLen N i) +
              2 * Real.pi * i / (sortedPrimes N).length) -
              Real.sin (2 * Real.pi * i / (sortedPrimes N).length),
           (expVec N d₀ i : ℝ))) =
        (if i = j then
          ((1 / (chainLen N j : ℝ)) •
            (Real.cos (1 * (2 * Real.pi * (expVec N d₀ j + 1 : ℕ) / chainLen N j) +
                2 * Real.pi * j / (sortedPrimes N).length) -
                Real.cos (2 * Real.pi * j / (sortedPrimes N).length),
             Real.sin (1 * (2 * Real.pi * (expVec N d₀ j + 1 : ℕ) / chainLen N j) +
                2 * Real.pi * j / (sortedPrimes N).length) -
                Real.sin (2 * Real.pi * j / (sortedPrimes N).length),
             ((expVec N d₀ j + 1 : ℕ) : ℝ))) -
          ((1 / (chainLen N j : ℝ)) •
            (Real.cos (1 * (2 * Real.pi * expVec N d₀ j / chainLen N j) +
                2 * Real.pi * j / (sortedPrimes N).length) -
                Real.cos (2 * Real.pi * j / (sortedPrimes N).length),
             Real.sin (1 * (2 * Real.pi * expVec N d₀ j / chainLen N j) +
                2 * Real.pi * j / (sortedPrimes N).length) -
                Real.sin (2 * Real.pi * j / (sortedPrimes N).length),
             (expVec N d₀ j : ℝ)))
        else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp [hexp i]
      · simp [hij, hexp i]
    simp_rw [hdiff]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Roots-of-unity sum over `Fin m` for `m ≥ 2` vanishes. -/
lemma sum_roots_of_unity_fin_zero {m : ℕ} (hm : 2 ≤ m) :
    (∑ i : Fin m, Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / (m : ℂ))) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_pow : ζ ^ m = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hm0]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨k, hk⟩
    have hfmt : (2 * Real.pi * Complex.I / (m : ℂ)) =
        (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hfmt2 : (k : ℤ) * (2 * Real.pi * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hfmt, hfmt2] at hk
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one] at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : (1 : ℝ) / (m : ℝ) = k := by
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have him2 : (2 * Real.pi) / (m : ℝ) = (k : ℝ) * (2 * Real.pi) := him
      have him3 : ((1 : ℝ) / (m : ℝ)) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
        calc
          ((1 : ℝ) / (m : ℝ)) * (2 * Real.pi) = (2 * Real.pi) / (m : ℝ) := by ring
          _ = (k : ℝ) * (2 * Real.pi) := him2
      exact mul_right_cancel₀ hpi him3
    have hpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    have hlt : (1 : ℝ) / (m : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast (by omega : 0 < m))]
      exact_mod_cast (by omega : 1 < m)
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast h1 ▸ hpos
    have hk_lt : k < (1 : ℤ) := by exact_mod_cast h1 ▸ hlt
    omega
  have hgeom : (∑ i : Fin m, ζ ^ (i : ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k), geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div]
  convert hgeom using 2 with i _
  dsimp [ζ]
  rw [← Complex.exp_nat_mul]
  ring_nf

/-- Shifted cosine and sine sums around a full regular `m`-gon vanish for `m ≥ 2`. -/
lemma sum_cos_sin_shifted_zero (θ : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    (∑ i : Fin m, Real.cos (θ + 2 * Real.pi * (i : ℝ) / (m : ℝ))) = 0 ∧
    (∑ i : Fin m, Real.sin (θ + 2 * Real.pi * (i : ℝ) / (m : ℝ))) = 0 := by
  have hz : (∑ i : Fin m, Complex.exp (↑(θ + 2 * Real.pi * (i : ℝ) / (m : ℝ)) * Complex.I)) = 0 := by
    have hfac : ∀ i : Fin m,
        Complex.exp (↑(θ + 2 * Real.pi * (i : ℝ) / (m : ℝ)) * Complex.I) =
          Complex.exp (↑θ * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / (m : ℂ)) := by
      intro i
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfac, ← Finset.mul_sum, sum_roots_of_unity_fin_zero hm, mul_zero]
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.re_sum, Complex.im_sum, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.zero_re, Complex.zero_im] at hre him
  exact ⟨hre, him⟩

/-- Every constant-multiplicity integer `N` with `m ≥ 2` distinct primes has zero horizontal apex
defect (`horizontalApex N = (0, 0)`), regardless of whether `a` is `1` (squarefree) or `≥ 2`. -/
theorem horizontalApex_eq_zero_of_const_exp {N a : ℕ}
    (hm : 2 ≤ (sortedPrimes N).length)
    (hconst : ∀ i : Fin (sortedPrimes N).length, N.factorization ((sortedPrimes N)[i]) = a) :
    horizontalApex N = (0, 0) := by
  unfold horizontalApex P97 embed chainLen expVec
  simp only [hconst, one_mul, Prod.fst_sum, Prod.snd_sum, one_div]
  have hc1 := (sum_cos_sin_shifted_zero (2 * Real.pi * (a : ℝ) / ((a + 1 : ℕ) : ℝ)) hm).1
  have hs1 := (sum_cos_sin_shifted_zero (2 * Real.pi * (a : ℝ) / ((a + 1 : ℕ) : ℝ)) hm).2
  have hc0 := (sum_cos_sin_shifted_zero 0 hm).1
  have hs0 := (sum_cos_sin_shifted_zero 0 hm).2
  simp only [zero_add] at hc0 hs0
  ext
  · calc
      (∑ x : Fin (sortedPrimes N).length,
          ((a + 1 : ℕ) : ℝ)⁻¹ *
            (Real.cos (2 * Real.pi * (a : ℝ) / ((a + 1 : ℕ) : ℝ) +
                2 * Real.pi * (x : ℝ) / ((sortedPrimes N).length : ℝ)) -
              Real.cos (2 * Real.pi * (x : ℝ) / ((sortedPrimes N).length : ℝ))))
          = ((a + 1 : ℕ) : ℝ)⁻¹ *
              ((∑ x : Fin (sortedPrimes N).length,
                  Real.cos (2 * Real.pi * (a : ℝ) / ((a + 1 : ℕ) : ℝ) +
                    2 * Real.pi * (x : ℝ) / ((sortedPrimes N).length : ℝ))) -
               (∑ x : Fin (sortedPrimes N).length,
                  Real.cos (2 * Real.pi * (x : ℝ) / ((sortedPrimes N).length : ℝ)))) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 0 := by rw [hc1, hc0]; ring
  · calc
      (∑ x : Fin (sortedPrimes N).length,
          ((a + 1 : ℕ) : ℝ)⁻¹ *
            (Real.sin (2 * Real.pi * (a : ℝ) / ((a + 1 : ℕ) : ℝ) +
                2 * Real.pi * (x : ℝ) / ((sortedPrimes N).length : ℝ)) -
              Real.sin (2 * Real.pi * (x : ℝ) / ((sortedPrimes N).length : ℝ))))
          = ((a + 1 : ℕ) : ℝ)⁻¹ *
              ((∑ x : Fin (sortedPrimes N).length,
                  Real.sin (2 * Real.pi * (a : ℝ) / ((a + 1 : ℕ) : ℝ) +
                    2 * Real.pi * (x : ℝ) / ((sortedPrimes N).length : ℝ))) -
               (∑ x : Fin (sortedPrimes N).length,
                  Real.sin (2 * Real.pi * (x : ℝ) / ((sortedPrimes N).length : ℝ)))) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 0 := by rw [hs1, hs0]; ring

lemma factorization_30_eq :
    Nat.factorization 30 =
      Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 5 1 := by
  have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
  rw [h30, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization (by norm_num),
    Nat.Prime.factorization (by norm_num),
    Nat.Prime.factorization (by norm_num)]

lemma factorization_900_eq :
    Nat.factorization 900 =
      Finsupp.single 2 2 + Finsupp.single 3 2 + Finsupp.single 5 2 := by
  have h900 : (900 : ℕ) = 30 * 30 := by norm_num
  rw [h900, Nat.factorization_mul (by norm_num) (by norm_num), factorization_30_eq]
  ext p
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

lemma primeFactors_30_eq : (30 : ℕ).primeFactors = ({2, 3, 5} : Finset ℕ) := by
  have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
  rw [h30, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  ext p
  simp [Finset.mem_insert, Finset.mem_singleton]

lemma primeFactors_900_eq : (900 : ℕ).primeFactors = ({2, 3, 5} : Finset ℕ) := by
  have h900 : (900 : ℕ) = 30 ^ 2 := by norm_num
  rw [h900, Nat.primeFactors_pow 30 (by norm_num), primeFactors_30_eq]

lemma finset_sort_three {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset ℕ).sort (· ≤ ·) = [a, b, c] := by
  have hnd : ([a, b, c] : List ℕ).Nodup := by
    simp [hab.ne, hbc.ne, (hab.trans hbc).ne]
  have hperm : List.Perm (({a, b, c} : Finset ℕ).sort (· ≤ ·)) [a, b, c] :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun x => by
      simp [Finset.mem_sort]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) (by simp [hab.le, hbc.le, (hab.trans hbc).le])

lemma sortedPrimes_30_eq : sortedPrimes 30 = [2, 3, 5] := by
  unfold sortedPrimes
  rw [primeFactors_30_eq]
  exact finset_sort_three (by norm_num) (by norm_num)

lemma sortedPrimes_900_eq : sortedPrimes 900 = [2, 3, 5] := by
  unfold sortedPrimes
  rw [primeFactors_900_eq]
  exact finset_sort_three (by norm_num) (by norm_num)

/-- Witness theorem: `N = 30` and `N = 900` both have zero horizontal apex defect,
yet `μ(30) = -1` and `μ(900) = 0`. Geometric closure alone cannot label `μ`. -/
theorem closure_cannot_label_moebius_30_900 :
    horizontalApex 30 = (0, 0) ∧
    horizontalApex 900 = (0, 0) ∧
    (ArithmeticFunction.moebius : ℕ → ℤ) 30 = -1 ∧
    (ArithmeticFunction.moebius : ℕ → ℤ) 900 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine horizontalApex_eq_zero_of_const_exp (a := 1) ?_ ?_
    · rw [sortedPrimes_30_eq]; norm_num
    · intro i
      rcases i with ⟨k, hk⟩
      rw [sortedPrimes_30_eq] at hk
      simp only [List.length_cons, List.length_nil] at hk
      simp only [sortedPrimes_30_eq, factorization_30_eq]
      interval_cases k <;> simp
  · refine horizontalApex_eq_zero_of_const_exp (a := 2) ?_ ?_
    · rw [sortedPrimes_900_eq]; norm_num
    · intro i
      rcases i with ⟨k, hk⟩
      rw [sortedPrimes_900_eq] at hk
      simp only [List.length_cons, List.length_nil] at hk
      simp only [sortedPrimes_900_eq, factorization_900_eq]
      interval_cases k <;> simp
  · have h23 : Nat.Coprime 2 3 := by decide
    have h65 : Nat.Coprime (2 * 3) 5 := by decide
    have h30 : (30 : ℕ) = (2 * 3) * 5 := by norm_num
    rw [h30, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h65,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h23,
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2),
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3),
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)]
    norm_num
  · refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree ?_
    intro hsf
    have h4 : 2 * 2 ∣ 900 := by decide
    have hu : IsUnit (2 : ℕ) := hsf 2 h4
    norm_num at hu

end FVLT.DivisorHelix
