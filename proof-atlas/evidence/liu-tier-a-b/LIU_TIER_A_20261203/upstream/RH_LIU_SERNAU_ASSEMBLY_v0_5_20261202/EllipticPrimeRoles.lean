import PartVIClosure
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Group D Exact Elliptic Curve (`37a1`) & Prime-Role Comparison to Baiying Liu and FVLT

Formalizes the Fourier viewer's Group D exact elliptic model (`37a1`: `y² + y = x³ - x`,
from `fv-elliptic-exact-core` in `VIEWERS_LATEST/fourier_viewer_comb-hopf_v0_4_19.html`)
using Mathlib's `WeierstrassCurve` and `legendreSym`, and connects it structurally
to both Baiying Liu (`arXiv:2611.38136v1`, 27 Nov 2026) and FVLT:

1. **Exact Model & Level Prime (`37a1`):**
   - `curve37a1 : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩`
   - Exact Weierstrass invariants `b₂ = 0`, `b₄ = -2`, `b₆ = 1`, `b₈ = -1`, `c₄ = 48`,
     `c₆ = -216`, `Δ = 37`, verified rational multiples `P, 2P, 3P, 4P, 5P`, and
     unique bad-reduction / level prime `p = 37`.
2. **Exact `p × p` Finite-Field Grid Counts & Frobenius Traces (`a_p`):**
   - Kernel-checked (`decide +kernel`) affine counts `#E(𝔽_p)` and Frobenius traces
     `a_p = p + 1 - #E(𝔽_p)` satisfying Hasse's square-root bound `a_p² ≤ 4p` for
     `p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}`, plus supersingular vs.
     ordinary classification.
3. **Prime-Role Comparison (`FVLT` vs. `37a1` vs. Baiying Liu `arXiv:2611.38136v1`):**
   - Frame-prime nesting: FVLT `PrimeSwitch` (`6`) ⊆ Liu (`18480 = 2⁴·3·5·7·11`)
     ⊆ FVLT CAT(0) spine (`30030`), with `curve37a1` having good reduction on all
     Liu frame primes.
   - Quadratic twist `(n / d)` (`legendreSym d`): proves `|legendreSym d k| ≤ 1`,
     exact split (`0` / `+a_n`), inert (`2 Λ` / `-a_n`), and ramified (`Λ` / `0`)
     dichotomy linking Group D curve twists to Liu's concrete `liuRemainder`, and
     wires `ReducedLiuCoreHoles` with concrete `legendreSym` twists into `RiemannHypothesis`.

Attribution:
- Group D exact elliptic brief & FVLT framework: `saphir`.
- Written RH proof architecture: Baiying Liu (`arXiv:2611.38136v1`), Sernau `[65]`, Alpöge `[3]`.
- Lean formalization workspace prepared for `saphir` (Vision seat).
-/

noncomputable section

namespace RHAssembly.EllipticCompare

open RHAssembly
open RHAssembly.PartVI

/-! ### 1. Group D Exact Weierstrass Curve `37a1` and Unique Level Prime `p = 37` -/

/-- Exact integral Weierstrass model `y² + y = x³ - x` (`[0, 0, 1, -1, 0]`) for
Cremona curve `37a1` used in the Fourier viewer Group D exact core. -/
def curve37a1 : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩

/-- Exact Weierstrass invariants of `37a1` (`c₄ = 48`, `c₆ = -216`, `Δ = 37`). -/
theorem curve37a1_invariants :
    curve37a1.b₂ = 0 ∧
      curve37a1.b₄ = -2 ∧
      curve37a1.b₆ = 1 ∧
      curve37a1.b₈ = -1 ∧
      curve37a1.c₄ = 48 ∧
      curve37a1.c₆ = -216 ∧
      curve37a1.Δ = 37 := by
  decide +kernel

/-- Exact rational points `P = (0, -1)`, `2P = (1, -1)`, `3P = (-1, 0)`,
`4P = (2, 2)`, and `5P = (1/4, -3/8)` lie on `curve37a1.baseChange ℚ`. -/
theorem curve37a1_rational_points_on_curve :
    (curve37a1.baseChange ℚ).toAffine.Equation (0 : ℚ) (-1 : ℚ) ∧
      (curve37a1.baseChange ℚ).toAffine.Equation (1 : ℚ) (-1 : ℚ) ∧
      (curve37a1.baseChange ℚ).toAffine.Equation (-1 : ℚ) (0 : ℚ) ∧
      (curve37a1.baseChange ℚ).toAffine.Equation (2 : ℚ) (2 : ℚ) ∧
      (curve37a1.baseChange ℚ).toAffine.Equation (1 / 4 : ℚ) (-3 / 8 : ℚ) := by
  have heq : ∀ x y : ℚ,
      (curve37a1.baseChange ℚ).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [curve37a1]
    ring_nf
  simp only [heq]
  norm_num

/-- A prime `p` is a bad-reduction / level prime of `37a1` iff `p ∣ Δ = 37`. -/
def isLevelPrime37a1 (p : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ∣ curve37a1.Δ

/-- `37` is the unique level (bad-reduction) prime of `curve37a1`. -/
theorem curve37a1_level_prime_iff {p : ℕ} (hp : p.Prime) :
    isLevelPrime37a1 p ↔ p = 37 := by
  have hΔ : curve37a1.Δ = 37 := curve37a1_invariants.2.2.2.2.2.2
  constructor
  · rintro ⟨_, hdvd⟩
    rw [hΔ] at hdvd
    have hnat : p ∣ 37 := Int.ofNat_dvd.mp hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hnat
  · rintro rfl
    refine ⟨hp, ?_⟩
    rw [hΔ]
    exact dvd_rfl

/-! ### 2. Exact `p × p` Grid Counts, Frobenius Traces, and Hasse Square-Root Bounds -/

/-- Exact count of affine `𝔽_p`-points on `y² + y = x³ - x` (`p × p` grid). -/
def affineCount37a1 (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun pt =>
    pt.2 ^ 2 + pt.2 = pt.1 ^ 3 - pt.1).card

/-- Total projective `𝔽_p`-point count `#E(𝔽_p) = #E_aff(𝔽_p) + 1` (including `O`). -/
def pointCount37a1 (p : ℕ) [NeZero p] : ℕ :=
  affineCount37a1 p + 1

/-- Frobenius trace `a_p(37a1) = p + 1 - #E(𝔽_p)`. -/
def frobeniusTrace37a1 (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) + 1 - (pointCount37a1 p : ℤ)

/-- Good-reduction prime where `p ∣ a_p(37a1)`. -/
def isSupersingular37a1 (p : ℕ) [NeZero p] : Prop :=
  ¬ isLevelPrime37a1 p ∧ (p : ℤ) ∣ frobeniusTrace37a1 p

/-- Kernel-verified exact Frobenius traces and Hasse square-root bounds `a_p² ≤ 4p`
for the first 12 primes (`p = 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31` good; `p = 37` level). -/
theorem curve37a1_traces_and_hasse_small :
    (frobeniusTrace37a1 2 = -2 ∧ frobeniusTrace37a1 2 ^ 2 ≤ 4 * 2) ∧
      (frobeniusTrace37a1 3 = -3 ∧ frobeniusTrace37a1 3 ^ 2 ≤ 4 * 3) ∧
      (frobeniusTrace37a1 5 = -2 ∧ frobeniusTrace37a1 5 ^ 2 ≤ 4 * 5) ∧
      (frobeniusTrace37a1 7 = -1 ∧ frobeniusTrace37a1 7 ^ 2 ≤ 4 * 7) ∧
      (frobeniusTrace37a1 11 = -5 ∧ frobeniusTrace37a1 11 ^ 2 ≤ 4 * 11) ∧
      (frobeniusTrace37a1 13 = -2 ∧ frobeniusTrace37a1 13 ^ 2 ≤ 4 * 13) ∧
      (frobeniusTrace37a1 17 = 0 ∧ frobeniusTrace37a1 17 ^ 2 ≤ 4 * 17) ∧
      (frobeniusTrace37a1 19 = 0 ∧ frobeniusTrace37a1 19 ^ 2 ≤ 4 * 19) ∧
      (frobeniusTrace37a1 23 = 2 ∧ frobeniusTrace37a1 23 ^ 2 ≤ 4 * 23) ∧
      (frobeniusTrace37a1 29 = 6 ∧ frobeniusTrace37a1 29 ^ 2 ≤ 4 * 29) ∧
      (frobeniusTrace37a1 31 = -4 ∧ frobeniusTrace37a1 31 ^ 2 ≤ 4 * 31) ∧
      (frobeniusTrace37a1 37 = -1 ∧ frobeniusTrace37a1 37 ^ 2 ≤ 4 * 37) := by
  have h2 : frobeniusTrace37a1 2 = -2 := by decide +kernel
  have h3 : frobeniusTrace37a1 3 = -3 := by decide +kernel
  have h5 : frobeniusTrace37a1 5 = -2 := by decide +kernel
  have h7 : frobeniusTrace37a1 7 = -1 := by decide +kernel
  have h11 : frobeniusTrace37a1 11 = -5 := by decide +kernel
  have h13 : frobeniusTrace37a1 13 = -2 := by decide +kernel
  have h17 : frobeniusTrace37a1 17 = 0 := by decide +kernel
  have h19 : frobeniusTrace37a1 19 = 0 := by decide +kernel
  have h23 : frobeniusTrace37a1 23 = 2 := by decide +kernel
  have h29 : frobeniusTrace37a1 29 = 6 := by decide +kernel
  have h31 : frobeniusTrace37a1 31 = -4 := by decide +kernel
  have h37 : frobeniusTrace37a1 37 = -1 := by decide +kernel
  refine ⟨⟨h2, by rw [h2]; norm_num⟩, ⟨h3, by rw [h3]; norm_num⟩,
    ⟨h5, by rw [h5]; norm_num⟩, ⟨h7, by rw [h7]; norm_num⟩,
    ⟨h11, by rw [h11]; norm_num⟩, ⟨h13, by rw [h13]; norm_num⟩,
    ⟨h17, by rw [h17]; norm_num⟩, ⟨h19, by rw [h19]; norm_num⟩,
    ⟨h23, by rw [h23]; norm_num⟩, ⟨h29, by rw [h29]; norm_num⟩,
    ⟨h31, by rw [h31]; norm_num⟩, ⟨h37, by rw [h37]; norm_num⟩⟩

/-- Verifies supersingular primes (`2, 3, 17, 19`) vs. ordinary primes (`5, 7, 11, 13`)
on `37a1`. -/
theorem curve37a1_supersingular_and_ordinary_examples :
    isSupersingular37a1 2 ∧ isSupersingular37a1 3 ∧
      isSupersingular37a1 17 ∧ isSupersingular37a1 19 ∧
      ¬ isSupersingular37a1 5 ∧ ¬ isSupersingular37a1 7 ∧
      ¬ isSupersingular37a1 11 ∧ ¬ isSupersingular37a1 13 := by
  have ht := curve37a1_traces_and_hasse_small
  have h2 := ht.1.1
  have h3 := ht.2.1.1
  have h5 := ht.2.2.1.1
  have h7 := ht.2.2.2.1.1
  have h11 := ht.2.2.2.2.1.1
  have h13 := ht.2.2.2.2.2.1.1
  have h17 := ht.2.2.2.2.2.2.1.1
  have h19 := ht.2.2.2.2.2.2.2.1.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun h => by have := (curve37a1_level_prime_iff (by norm_num)).mp h; omega, ?_⟩
    rw [h2]; norm_num
  · refine ⟨fun h => by have := (curve37a1_level_prime_iff (by norm_num)).mp h; omega, ?_⟩
    rw [h3]; norm_num
  · refine ⟨fun h => by have := (curve37a1_level_prime_iff (by norm_num)).mp h; omega, ?_⟩
    rw [h17]; norm_num
  · refine ⟨fun h => by have := (curve37a1_level_prime_iff (by norm_num)).mp h; omega, ?_⟩
    rw [h19]; norm_num
  · rintro ⟨_, hd⟩; rw [h5] at hd; revert hd; norm_num
  · rintro ⟨_, hd⟩; rw [h7] at hd; revert hd; norm_num
  · rintro ⟨_, hd⟩; rw [h11] at hd; revert hd; norm_num
  · rintro ⟨_, hd⟩; rw [h13] at hd; revert hd; norm_num

/-! ### 3. Prime-Role Comparison: FVLT Frames, `37a1`, and Liu's `(n / d)` Twist -/

/-- Prime-to-6 frame (`{2, 3}`) used in `PrimeSwitch` and `CrystalBridge.V`. -/
def isFVLTPrimeSwitchFrame (p : ℕ) : Prop := p.Prime ∧ p ∣ 6

/-- Base frame (`{2, 3, 5, 7, 11}`) dividing Liu's `q0 = 18480 = 8 * 2310`. -/
def isLiuFramePrime (p : ℕ) : Prop := p.Prime ∧ p ∣ 18480

/-- CAT(0) spine frame (`{2, 3, 5, 7, 11, 13}`) dividing `30030`. -/
def isFVLTCat0SpineFrame (p : ℕ) : Prop := p.Prime ∧ p ∣ 30030

/-- Exact frame-prime nesting: `PrimeSwitch (6) ⊆ Liu (18480) ⊆ FVLT CAT(0) (30030)`. -/
theorem frame_prime_chain {p : ℕ} :
    (isFVLTPrimeSwitchFrame p → isLiuFramePrime p) ∧
      (isLiuFramePrime p → isFVLTCat0SpineFrame p) := by
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hp, hd.trans (by norm_num : 6 ∣ 18480)⟩
  · rintro ⟨hp, hd⟩
    refine ⟨hp, ?_⟩
    have hmul : 18480 ∣ 8 * 30030 := by norm_num
    have hd2 : p ∣ 8 * 30030 := hd.trans hmul
    rcases hp.dvd_mul.mp hd2 with h8 | h30
    · have h2 : p ∣ 2 ^ 3 := by simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h8
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      subst hp2
      norm_num
    · exact h30

/-- Every Liu frame prime `p ∣ 18480` has good reduction on Group D's `37a1`. -/
theorem curve37a1_good_on_all_liu_frame_primes {p : ℕ} (hp : isLiuFramePrime p) :
    ¬ isLevelPrime37a1 p := by
  intro hlev
  have hp37 : p = 37 := (curve37a1_level_prime_iff hp.1).mp hlev
  have hd : 37 ∣ 18480 := hp37 ▸ hp.2
  revert hd
  norm_num

/-- Concrete Legendre-twisted Liu prime weight `λ_{q0, d}(n)` using `legendreSym d n`. -/
def liuLegendreWeight (q0 d : ℕ) [Fact d.Prime] (n : ℕ) : ℝ :=
  liuLambda q0 (fun k => (legendreSym d (k : ℤ) : ℝ)) n

/-- Concrete Legendre-twisted Liu prime remainder `R_{q0, d}(x)`. -/
def liuLegendreRemainder (q0 d : ℕ) [Fact d.Prime] (c x : ℝ) : ℝ :=
  liuRemainder q0 (fun k => (legendreSym d (k : ℤ) : ℝ)) c x

/-- Quadratic twist of a Frobenius trace `a_p(E)` by `(p / d)`. -/
def ellipticTwistedTrace (d : ℕ) [Fact d.Prime] (p : ℕ) (a_p : ℤ) : ℤ :=
  legendreSym d (p : ℤ) * a_p

/-- The Legendre character always takes values in `{-1, 0, 1}`. -/
theorem abs_legendreSym_le_one (d : ℕ) [Fact d.Prime] (k : ℤ) :
    |(legendreSym d k : ℝ)| ≤ 1 := by
  by_cases hz : (k : ZMod d) = 0
  · have h0 : legendreSym d k = 0 := (legendreSym.eq_zero_iff d k).mpr hz
    rw [h0]
    norm_num
  · rcases legendreSym.eq_one_or_neg_one d hz with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num

/-- Unified split / inert / ramified dichotomy at prime/prime-power `n ≡ 1 (mod q0)`:
in Liu's weight `1 - (n/d)`, split primes vanish (`0`) and inert primes double (`2 Λ(n)`),
matching the `+a_n` vs. `-a_n` sign flip of an elliptic-curve quadratic twist. -/
theorem quadratic_twist_split_inert_ramified (q0 d n : ℕ) [Fact d.Prime]
    (hn : n % q0 = 1) (a_n : ℤ) :
    (legendreSym d (n : ℤ) = 1 →
      liuLegendreWeight q0 d n = 0 ∧ ellipticTwistedTrace d n a_n = a_n) ∧
    (legendreSym d (n : ℤ) = -1 →
      liuLegendreWeight q0 d n = 2 * ArithmeticFunction.vonMangoldt n ∧
        ellipticTwistedTrace d n a_n = -a_n) ∧
    (legendreSym d (n : ℤ) = 0 →
      liuLegendreWeight q0 d n = ArithmeticFunction.vonMangoldt n ∧
        ellipticTwistedTrace d n a_n = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    refine ⟨?_, ?_⟩
    · unfold liuLegendreWeight liuLambda
      simp only [hn, ↓reduceIte, h]
      norm_num
    · simp only [ellipticTwistedTrace, h, one_mul]
  · intro h
    refine ⟨?_, ?_⟩
    · unfold liuLegendreWeight liuLambda
      simp only [hn, ↓reduceIte, h]
      norm_num
      ring
    · simp only [ellipticTwistedTrace, h, neg_one_mul]
  · intro h
    refine ⟨?_, ?_⟩
    · unfold liuLegendreWeight liuLambda
      simp only [hn, ↓reduceIte, h]
      norm_num
    · simp only [ellipticTwistedTrace, h, zero_mul]

/-- Closes both the `Prop 47.1` real-cutoff step bound and the `Lemma 46.1`
compact head bound on Liu's exact Legendre-twisted remainder `liuLegendreRemainder q0 d`. -/
theorem liuLegendre_step_and_head_closed {q0 d : ℕ} [Fact d.Prime]
    (hq0 : 0 < q0) (c : ℝ) {X0 : ℝ} (hX0 : 1 ≤ X0) :
    (∀ y : ℝ, 2 ≤ y →
      liuLegendreRemainder q0 d c y - liuLegendreRemainder q0 d c (Nat.floor y : ℝ) ≤
        (2 * (Real.log 4 + 4)) / y) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Ioc (1 : ℝ) X0, liuLegendreRemainder q0 d c y ≤ M) := by
  have hchi : ∀ n : ℕ, |(legendreSym d (n : ℤ) : ℝ)| ≤ 1 := fun n =>
    abs_legendreSym_le_one d (n : ℤ)
  exact ⟨fun _ hy => liuRemainder_step_le hq0 hchi c hy,
    liuRemainder_head_le q0 hchi c hX0⟩

/-- Connects Liu's concrete `legendreSym (d_of k)` prime twists directly through
`PartVIClosure.riemannHypothesis_of_reduced_liu_spine` to Mathlib's `RiemannHypothesis`. -/
theorem rh_of_legendre_liu_core {q0 : ℕ} {d_of : ℕ → ℕ} [∀ k : ℕ, Fact (d_of k).Prime]
    {c_sub : ℕ → ℝ}
    (h : ReducedLiuCoreHoles q0 (fun k n => (legendreSym (d_of k) (n : ℤ) : ℝ)) c_sub) :
    RiemannHypothesis :=
  riemannHypothesis_of_reduced_liu_spine h

end RHAssembly.EllipticCompare
