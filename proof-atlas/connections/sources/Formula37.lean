import Bounds37

namespace FVLT.Curve37
open WeierstrassCurve FVLT.BSD Filter Topology
noncomputable section

def sample : Fin 12 → ℤ :=
  ![415302,-89307,-23022,3223,-757,574,-25,0,11,2,-1,0]

theorem sampleSum : ∑ i, sample i = 306000 := by
  norm_num [Fin.sum_univ_succ,sample]

theorem derivativeBounds (v : Fin 12 → ℝ) (tail : ℕ → ℝ) (e : ℝ)
    (boxes : ∀ i, |1000000 * v i - sample i| ≤ 3)
    (bound : ∀ n, |tail n| ≤ (1/4096:ℝ)*(1/2)^n)
    (hs : HasSum tail e) :
    3/10 < (∑ i, v i) + e ∧ (∑ i, v i) + e < 31/100 := by
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1/4096:ℝ)
  have top := hasSum_le (fun n => (abs_le.mp (bound n)).2) hs geom
  have bot := hasSum_le (fun n => (abs_le.mp (bound n)).1) geom.neg hs
  have mid := Finset.abs_sum_le_sum_abs (fun i => 1000000 * v i - (sample i : ℝ)) Finset.univ
  have h := mid.trans (Finset.sum_le_sum (fun i _ => boxes i))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Int.cast_sum,sampleSum] at h
  norm_num at h top bot
  constructor <;> linarith [abs_le.mp h]

theorem simpleZero {L : ℂ → ℂ} (ha : AnalyticAt ℂ L 1)
    (hr : meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ))
    (hz : L 1 = 0) (hn : deriv L 1 ≠ 0) : Module.finrank ℤ E.Point = 1 := by
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hn] at hr
  have he : (1 : WithTop ℤ) = (Module.finrank ℤ E.Point : WithTop ℤ) := hr
  exact_mod_cast he.symm

/-- The leading formula specialized to the actual rank-theorem continuation.
    The bounds refer to an expansion with 12 leading terms followed by the tail.
    Group and analytic inputs are explicit hypotheses. -/
theorem certificate :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
    ∀ (v : Fin 12 → ℝ) (tail : ℕ → ℝ) (e M hi lo H : ℝ) (u : ℕ → ℝ) (a b h : ℕ),
    L 1 = 0 → deriv L 1 = (((∑ i, v i) + e : ℝ) : ℂ) →
    (∀ i, |1000000 * v i - sample i| ≤ 3) →
    (∀ n, |tail n| ≤ (1/4096:ℝ)*(1/2)^n) → HasSum tail e →
    -(6:ℝ)/5 < lo → hi < 9/10 → 0 < M → M ≤ Real.sqrt (hi-lo) →
    u 6 = Real.log size6 → (∀ n ≥ 6, 4*u n - 6 ≤ u (n+1)) →
    Tendsto (fun n => u n / 4^n) atTop (𝓝 H) →
    0 < b → 0 < h → ((∑ i, v i) + e)*b = 2*Real.pi/M * H * a →
    (∀ p : ℕ, p.Prime → 0 ≤ discrepancy a b h p) →
    Module.finrank ℤ E.Point = 1 ∧ h = 1 ∧
      lead L = ((2*Real.pi/M * H : ℝ) : ℂ) := by
  obtain ⟨L,hL,ha,hr,_,hj⟩ := analyticLeading E
  refine ⟨L,hL,ha,?_⟩
  intro v tail e M hi lo H u a b h hz hd boxes bound hs hlow hhi hp hagm seed step lim hb hh rat lower
  obtain ⟨h1,h2⟩ := derivativeBounds v tail e boxes bound hs
  have hpos : 0 < (∑ i, v i) + e := by linarith
  have hn : deriv L 1 ≠ 0 := by rw [hd]; exact_mod_cast hpos.ne'
  have rank := simpleZero ha hr hz hn
  rw [rank] at hj
  have he : deriv L 1 = lead L := by simpa using hj
  obtain ⟨one,D⟩ := benchmark37 hpos h2 (period hlow hhi hp hagm)
    (heightLimit u H seed step lim) hb hh rat (lower 2 Nat.prime_two) (fun p pp _ => lower p pp)
  exact ⟨rank,one,he.symm.trans (hd.trans (congrArg Complex.ofReal D))⟩

#print axioms sampleSum
#print axioms derivativeBounds
#print axioms simpleZero
#print axioms certificate
end
end FVLT.Curve37
