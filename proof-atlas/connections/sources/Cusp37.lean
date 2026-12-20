import Level37
namespace FVLT.Curve37
open OAI.NumberTheory OAI.NumberTheory.RankCircuits.XL.Classic
open Cadence CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open scoped Real
noncomputable section
set_option maxHeartbeats 2300000

theorem rayMatch {A : Atlas} (h : DataMatch A) (f : CuspForm (Gamma0 37) 2)
    (hs : Score f A.tune) : Matches (fun x => f (ray (√37) x)) := by
  intro t ht
  have hp : 0 < t := by linarith
  have u := score_ray hs (show 0 < c37*t from mul_pos cp hp)
  have e : ray (2*π) (c37*t) = ray (√37) t := by
    unfold ray c37
    rw [show 2*π / √37 * t / (2*π) = t / √37 by field_simp]
  rw [e] at u
  have j := (hasSum_nat_add_iff (f := fun n : ℕ => A.tune n * (Real.exp (-(n : ℝ) * (c37*t)) : ℂ))
    1 (g:= f (ray (√37) t))).mpr (by simpa using u)
  apply j.congr_fun
  intro i
  unfold Atlas.tune a37 kernel
  rw [coeffMatch h]
  push_cast
  congr 2
  ring

-- Construction uses the strong functional equation pair from the pinned
-- OpenAI/math Cadence.fe proof, with the derivative evaluated separately.
theorem plainDerivative {A : Atlas} (h : DataMatch A) (f : CuspForm (Gamma0 37) 2)
    (hs : Score f A.tune) (w : ℂ) (hw : w ≠ 0)
    (he : fricke 37 f = -w • (f : ℍ → ℂ)) (hz : plain f 1 = 0) :
    w = -1 ∧ deriv (plain f) 1 = (D37:ℂ) := by
  have hd : 0 < √(↑(37:ℕ):ℝ) := by positivity
  have hi := (f.holo'.continuous.comp_continuousOn (ray_cont hd)).locallyIntegrableOn
    (μ := volume) measurableSet_Ioi
  let B : WeakFEPair ℂ := {
    f := fun x => f (ray (√(↑(37:ℕ):ℝ)) x)
    g := fun x => f (ray (√(↑(37:ℕ):ℝ)) x)
    k := 2
    ε := w
    f₀ := 0
    g₀ := 0
    hf_int := hi
    hg_int := hi
    hk := by norm_num
    hε := hw
    h_feq := ray_invert he
    hf_top := rapid hd f
    hg_top := rapid hd f }
  have hB : IsStrongFEPair B := ⟨rfl,rfl⟩
  have hmatch : Matches B.f := by
    change Matches (fun x => f (ray (√(↑(37:ℕ):ℝ)) x))
    push_cast
    exact rayMatch h f hs
  have hzero : mellin B.f 1 = 0 := by
    change completed f 1 = 0
    rw [plain_complete (by norm_num : 0 < (1:ℂ).re),hz,mul_zero]
  have inv (x : ℝ) (hx : 0 < x) : B.f x⁻¹ = w*(x:ℂ)^2 * B.f x := by
    simpa only [one_div,Real.rpow_two,Complex.ofReal_pow,smul_eq_mul] using ray_invert he x hx
  obtain ⟨sgn,d⟩ := momentDerivative B hB hmatch w inv hzero
  refine ⟨sgn,?_⟩
  have hl := (plain_diff (fe hw he).1).analyticAt (1:ℂ)
  have hk : DifferentiableAt ℂ (fun s => Cadence.scale 37 s * Complex.Gamma s) 1 := by
    apply DifferentiableAt.mul
    · unfold Cadence.scale
      fun_prop (disch:=first | left; exact_mod_cast (show (2*π/√(↑(37:ℕ):ℝ)) ≠ 0 by positivity) | positivity)
    · exact Complex.differentiableAt_Gamma 1 (by intro n e; have v := congrArg Complex.re e; simp at v; linarith [(show (0:ℝ)≤n by positivity)])
  apply unscale (J:=completed f) hl hz hk _ _ d
  · norm_num [Cadence.scale,c37,Complex.cpow_neg]
  · filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
      (show (0:ℝ)<(1:ℂ).re by norm_num)] with s hs'
    exact plain_complete hs'

#print axioms rayMatch
#print axioms plainDerivative
end
end FVLT.Curve37
