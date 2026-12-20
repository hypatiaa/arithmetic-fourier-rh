import OAI.NumberTheory.BSD.WeakBSD
import Goldbach

/- The leading term on the analytic side and its behavior under Euler factors. -/
noncomputable section
open Filter Topology WeierstrassCurve
namespace FVLT.BSD

def lead (L : ℂ → ℂ) := meromorphicTrailingCoeffAt L 1

/-- The punctured limit is independent of the choice of value at the center. -/
theorem rankLimit (E : Affine ℚ) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ) ∧
      lead L ≠ 0 ∧ Tendsto (fun s => L s / (s - 1) ^ Module.finrank ℤ E.Point)
         (𝓝[≠] 1) (𝓝 (lead L)) := by
  obtain ⟨L,hL,hr⟩ := Affine.Rat.weakBSD E
  have hm : MeromorphicAt L 1 := hL.1 1
  refine ⟨L,hL,hr,hm.meromorphicTrailingCoeffAt_ne_zero (by rw [hr]; simp),?_⟩
  have ht := hm.tendsto_nhds_meromorphicTrailingCoeffAt
  rw [hr] at ht
  unfold lead
  convert ht using 1
  ext s
  simp [Pi.pow_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- A nonvanishing analytic multiplier preserves the order, but rescales the lead. -/
theorem unitEffect {L g : ℂ → ℂ} (hm : MeromorphicAt L 1)
    (hg : AnalyticAt ℂ g 1) (hn : g 1 ≠ 0) :
    meromorphicOrderAt (g * L) 1 = meromorphicOrderAt L 1 ∧
    lead (g * L) = g 1 * lead L := by
  refine ⟨meromorphicOrderAt_mul_of_ne_zero hg hn, ?_⟩
  unfold lead
  rw [hg.meromorphicAt.meromorphicTrailingCoeffAt_mul hm,
      hg.meromorphicTrailingCoeffAt_of_ne_zero hn]

/-- Evaluate the pair of reciprocal roots with a common radius.
    Specialization to a good prime requires the arithmetic trace and determinant. -/
theorem phasePolynomial (θ : ℝ) (w z : ℂ) :
    (1 - w * Goldbach.phase (-θ) * z) * (1 - w * Goldbach.phase θ * z) =
      1 - (2 * w * (Real.cos θ : ℂ)) * z + w^2 * z^2 := by
  have hs : Goldbach.phase (-θ) + Goldbach.phase θ = 2 * (Real.cos θ : ℂ) := by
    simpa [Goldbach.phase] using Goldbach.centered 0 θ
  have hp : Goldbach.phase (-θ) * Goldbach.phase θ = 1 := by
    rw [← Goldbach.phase_add, neg_add_cancel]
    simp [Goldbach.phase]
  linear_combination (-w*z) * hs + (w^2*z^2) * hp

def invPower (p s : ℂ) := Complex.exp (-s * Complex.log p)
theorem center (p : ℂ) (hp : p ≠ 0) : invPower p 1 = p⁻¹ := by
  simp [invPower, Complex.exp_neg, Complex.exp_log hp]

/-- At a good prime the inverse Euler factor at the center is #E(F_p)/p.
    The hypotheses supply the trace law and the point count. -/
theorem goodRemoval {L : ℂ → ℂ} (hm : MeromorphicAt L 1) (θ : ℝ)
    (p w points : ℂ) (hp : p ≠ 0) (hn : points ≠ 0)
    (hd : w^2 = p) (ha : 2*w*(Real.cos θ : ℂ) = p+1-points) :
    let g := fun s => (1 - w*Goldbach.phase (-θ)*invPower p s) *
       (1 - w*Goldbach.phase θ*invPower p s)
    meromorphicOrderAt (g * L) 1 = meromorphicOrderAt L 1 ∧
    lead (g * L) = (points/p) * lead L := by
  intro g
  have h1 : g 1 = points/p := by
    dsimp [g]
    rw [phasePolynomial,hd,ha,center p hp]
    field_simp
    ring
  have hg : AnalyticAt ℂ g 1 := by unfold g invPower; fun_prop
  rw [← h1]
  exact unitEffect hm hg (by rw [h1]; exact div_ne_zero hn hp)

/-- The 37a1 local-factor calculation, conditional on identifying that Euler factor. -/
theorem omit37 {L : ℂ → ℂ} (hm : MeromorphicAt L 1) :
    let g := fun s => 1 + invPower 37 s
    meromorphicOrderAt (g * L) 1 = meromorphicOrderAt L 1 ∧
    lead (g * L) = 38/37 * lead L := by
  intro g
  have h1 : g 1 = 38/37 := by
    dsimp [g]
    rw [center 37 (by norm_num)]
    norm_num
  have hg : AnalyticAt ℂ g 1 := by unfold g invPower; fun_prop
  rw [← h1]
  exact unitEffect hm hg (by rw [h1]; norm_num)

theorem omit37_changes_lead {L : ℂ → ℂ} (hm : MeromorphicAt L 1)
    (hne : lead L ≠ 0) :
    lead ((fun s => 1 + invPower 37 s) * L) ≠ lead L := by
  rw [(omit37 hm).2]
  intro h
  have : (38:ℂ)/37 = 1 := mul_right_cancel₀ hne (h.trans (one_mul _).symm)
  norm_num at this

#print axioms rankLimit
#print axioms unitEffect
#print axioms phasePolynomial
#print axioms goodRemoval
#print axioms omit37
#print axioms omit37_changes_lead
end FVLT.BSD
