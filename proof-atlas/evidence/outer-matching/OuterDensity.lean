import OuterMatching
import CoprimeSquarefree
import Verified

namespace OuterDensity
open OuterMatching Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius Topology
noncomputable section

def partialSum (f : ℕ → ℝ) (t : ℕ) := ∑ n ∈ Icc 1 t, f n
def weighted (f : ℕ → ℝ) (t : ℕ) := ∑ n ∈ Icc 1 t, f n * (OuterMatching.harmonic (t/n) : ℝ)
def oddSq (n : ℕ) : ℝ := if n%2=1 then (μ n : ℝ)^2 else 0

private theorem quot_ratio (k : ℕ) :
    Tendsto (fun t : ℕ => ((t/k : ℕ) : ℝ)/t) atTop (𝓝 ((k : ℝ)⁻¹)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R:=ℝ) (inv_nonneg.mpr (Nat.cast_nonneg k))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def, mul_comm (k:ℝ)⁻¹, ← div_eq_mul_inv, Nat.floor_div_eq_div] using h

private theorem scaled {F : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun t : ℕ => F t/t) atTop (𝓝 a)) (k : ℕ) (hk : 0<k) :
    Tendsto (fun t : ℕ => F (t/k)/t) atTop (𝓝 (a/k)) := by
  have kt : Tendsto (fun t : ℕ => t/k) atTop atTop := tendsto_atTop.2 fun b =>
    eventually_atTop.2 ⟨b*k,fun _ ht => (Nat.le_div_iff_mul_le hk).2 ht⟩
  have lim := (h.comp kt).mul (quot_ratio k)
  rw [div_eq_mul_inv]
  apply lim.congr'
  filter_upwards [eventually_ge_atTop k] with t ht
  have hp : (0:ℝ)<↑(t/k) := by exact_mod_cast Nat.div_pos ht hk
  dsimp
  field_simp

private theorem harmonic_Icc (t : ℕ) :
    (OuterMatching.harmonic t : ℝ) = ∑ n ∈ Icc 1 t, (n:ℝ)⁻¹ := by
  change _ = ∑ n ∈ Ioc 0 t, (n:ℝ)⁻¹
  induction t with
  | zero => simp [OuterMatching.harmonic]
  | succ t ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le t), ← ih]
    simp [OuterMatching.harmonic,sum_range_succ]

private theorem cutoff_filter (t k : ℕ) : ((Icc 1 t).filter (fun n => n≤t/k)) = Icc 1 (t/k) := by
  ext n
  simp only [mem_filter,mem_Icc]
  have := Nat.div_le_self t k
  omega

private theorem weighted_flip (f : ℕ → ℝ) (t : ℕ) :
    weighted f t = ∑ k ∈ Icc 1 t, partialSum f (t/k)/k := by
  unfold weighted
  calc
    _ = ∑ n ∈ Icc 1 t, ∑ k ∈ Icc 1 t, if k≤t/n then f n/k else 0 := by
      apply sum_congr rfl
      intro n _
      rw [← sum_filter,cutoff_filter,harmonic_Icc,mul_sum]
      simp only [div_eq_mul_inv]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      have hp := (mem_Icc.mp hk).1
      calc
        _ = ∑ n ∈ Icc 1 t, if n≤t/k then f n/k else 0 := by
          apply sum_congr rfl
          intro n hn
          simp only [Nat.le_div_iff_mul_le (show 0<n from (mem_Icc.mp hn).1),
              Nat.le_div_iff_mul_le (show 0<k from hp),Nat.mul_comm k n]
        _ = _ := by rw [← sum_filter,cutoff_filter,← sum_div]; rfl

private theorem partialSum_zero (f : ℕ → ℝ) : partialSum f 0=0 := by simp [partialSum]

theorem harmonic_mean {f : ℕ → ℝ} {a : ℝ} (hf : ∀ t, |partialSum f t| ≤ t)
    (ha : Tendsto (fun t : ℕ => partialSum f t/t) atTop (𝓝 a)) :
    Tendsto (fun t : ℕ => weighted f t/t) atTop (𝓝 (a*(Real.pi^2/6))) := by
  let F := fun (t k : ℕ) => partialSum f (t/k)/(t:ℝ)/(k:ℝ)
  have lim (k : ℕ) : Tendsto (fun t => F t k) atTop (𝓝 (a*(1/(k:ℝ)^2))) := by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp [F]
    have h := (scaled ha k hk).div_const (k:ℝ)
    convert h using 1; ring
  have bound (t k : ℕ) : ‖F t k‖ ≤ 1/(k:ℝ)^2 := by
    by_cases ht : t=0
    · simp [ht,F]
    by_cases hk : k=0
    · simp [hk,F]
    have hle : (↑(t/k) : ℝ)*(k:ℝ) ≤ t := by exact_mod_cast Nat.div_mul_le_self t k
    have h' := hf (t/k)
    have ht' : (0:ℝ)<t := by positivity
    have hk' : (0:ℝ)<k := by positivity
    simp only [F,Real.norm_eq_abs,abs_div,abs_of_pos ht',abs_of_pos hk']
    field_simp
    have h := (mul_le_mul_of_nonneg_right h' hk'.le).trans hle
    nlinarith [mul_le_mul_of_nonneg_right h hk'.le]
  have h := tendsto_tsum_of_dominated_convergence hasSum_zeta_two.summable lim
    (Eventually.of_forall fun t k => bound t k)
  rw [(hasSum_zeta_two.mul_left a).tsum_eq] at h
  apply h.congr
  intro t
  rw [tsum_eq_sum (s:=Icc 1 t) (fun k hk => by
    by_cases hz : k=0
    · simp [F,hz]
    have hlt : t<k := by simpa [mem_Icc,show 1≤k by omega] using hk
    simp [F,Nat.div_eq_of_lt hlt,partialSum_zero]),weighted_flip,sum_div]
  apply sum_congr rfl
  intro k _
  dsimp [F]
  ring

private theorem partial_bound (f : ℕ → ℝ) (h : ∀ n, |f n| ≤ 1) (t : ℕ) :
    |partialSum f t| ≤ t := by
  unfold partialSum
  exact (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun n _ => h n)).trans_eq (by simp))

private theorem odd_bound (n : ℕ) : |oddSq n| ≤ 1 := by
  have h : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=n)
  rw [oddSq]
  split_ifs
  · rw [abs_pow]; nlinarith [abs_nonneg (μ n : ℝ)]
  · norm_num

private theorem odd_count (t : ℕ) : partialSum oddSq t = AtlasPairs.count 2 t := by
  simp only [partialSum,oddSq,AtlasPairs.count,Nat.floor_natCast,sum_filter,
    Nat.coprime_two_right,Nat.odd_iff]

private theorem odd_limit :
    Tendsto (fun t : ℕ => partialSum oddSq t/t) atTop (𝓝 (4/Real.pi^2)) := by
  have dens : AtlasPairs.density 2=4/Real.pi^2 := by
    norm_num [AtlasPairs.density,Nat.prime_two.primeFactors]; ring
  have sq : Tendsto (fun t : ℕ => (Real.sqrt (t:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g:=fun t : ℕ => 24*(Real.sqrt (t:ℝ))⁻¹) _ (by simpa using sq.const_mul 24)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hs := Real.sqrt_pos.mpr ht'
  have h := AtlasPairs.uniform_squarefree 2 (by decide) (t:ℝ) (by exact_mod_cast ht)
  rw [dens,← odd_count] at h
  norm_num [Nat.prime_two.primeFactors] at h
  have id : partialSum oddSq t/(t:ℝ) - 4/Real.pi^2 =
      (partialSum oddSq t - (t:ℝ)*(4/Real.pi^2))/t := by field_simp
  rw [Real.norm_eq_abs,id,abs_div,abs_of_pos ht']
  apply (div_le_iff₀ ht').mpr
  calc
    _ ≤ 24*Real.sqrt (t:ℝ) := h
    _ = _ := by field_simp; nlinarith [Real.sq_sqrt ht'.le]

private theorem mertens_limit :
    Tendsto (fun t : ℕ => partialSum (fun n => (μ n : ℝ)) t/t) atTop (𝓝 0) := by
  obtain ⟨a,C,ha,_,hM⟩ := RHConnections.FinitePerron.quantitative_natural_mertens
  have grow : Tendsto (fun t : ℕ => Real.sqrt (Real.log (t:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have decay := Real.tendsto_exp_atBot.comp (grow.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
       (g:=fun t : ℕ => C*Real.exp (-a*Real.sqrt (Real.log (t:ℝ)))) _ (by simpa using decay.const_mul C)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with t ht
  have hp := (Real.exp_pos 1).trans_le ht
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h := hM t ht
  change |partialSum (fun n => (μ n : ℝ)) t| ≤ _ at h
  linarith

private theorem sign_limit :
    Tendsto (fun t : ℕ => (signedRow t : ℝ)/t) atTop (𝓝 0) := by
  have h := harmonic_mean (partial_bound _ (fun n => by exact_mod_cast abs_moebius_le_one (n:=n))) mertens_limit
  simp only [zero_mul] at h
  apply h.congr
  intro t
  rw [← harmonic_row]
  simp [weighted]

private theorem sq_repr (t : ℕ) :
    pairedMass t = ∑ q ∈ roots t, (μ q : ℚ)^2 * credit t q := by
  unfold pairedMass outerMass part
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  have hm := abs_le.mp (abs_moebius_le_one (n:=q))
  have cases : μ q = -1 ∨ μ q = 0 ∨ μ q = 1 := by omega
  rcases cases with h|h|h <;> by_cases ho : t<2*q <;> simp [h,ho]

private theorem odd_weighted (t : ℕ) :
    weighted oddSq t = ∑ q ∈ roots t, (μ q : ℝ)^2 * (OuterMatching.harmonic (t/q) : ℝ) := by
  simp [weighted,oddSq,roots,sum_filter,ite_mul]

private theorem roots_sub (t : ℕ) : roots (t/2) ⊆ roots t := by
  intro q h; simp only [roots,mem_filter,mem_Icc] at h ⊢; omega

private theorem mass_weighted (t : ℕ) :
    (pairedMass t : ℝ) = weighted oddSq t - weighted oddSq (t/2) := by
  rw [sq_repr,odd_weighted,odd_weighted]
  push_cast
  have ex : (∑ q ∈ roots (t/2), (μ q : ℝ)^2 * (OuterMatching.harmonic (t/2/q) : ℝ)) =
      ∑ q ∈ roots t, (μ q : ℝ)^2 * (OuterMatching.harmonic (t/2/q) : ℝ) := by
    apply sum_subset (roots_sub t)
    intro q h hn
    simp only [roots,mem_filter,mem_Icc] at h hn
    have : t/2<q := by omega
    simp [Nat.div_eq_of_lt this,OuterMatching.harmonic]
  rw [ex,← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  simp [credit,Nat.div_div_eq_div_mul,mul_sub]

private theorem outer_count (t : ℕ) :
    (outerMass t : ℝ) = partialSum oddSq t - partialSum oddSq (t/2) := by
  have count (j : ℕ) : partialSum oddSq j = ∑ q ∈ roots j, (μ q : ℝ)^2 := by
    simp [partialSum,oddSq,roots,sum_filter]
  rw [count,count,← sum_sdiff (roots_sub t)]
  have diff : roots t \ roots (t/2) = (roots t).filter (fun q => t<2*q) := by
    ext1 q
    simp only [Finset.mem_sdiff,roots,mem_filter,mem_Icc]; omega
  rw [diff,sum_filter,add_sub_cancel_right]
  unfold outerMass part
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hm := abs_le.mp (abs_moebius_le_one (n:=q))
  have hs : μ q = -1 ∨ μ q = 0 ∨ μ q = 1 := by omega
  have ht := (mem_Icc.mp (mem_filter.mp hq).1).2
  by_cases ho : t<2*q
  · have hu := outer_unit (t:=t) (q:=q) ⟨ho,ht⟩
    rcases hs with h|h|h <;> simp [ho,h,hu]
  · rcases hs with h|h|h <;> simp [ho,h]

theorem unconditional_deficit_density :
    Tendsto (fun t : ℕ => (demand t : ℝ)/t) atTop (𝓝 (2/Real.pi^2-1/6)) := by
  apply deficit_density _ _ sign_limit
  · have h := odd_limit.sub (scaled odd_limit 2 (by decide))
    convert h using 1
    · ext t; rw [outer_count,sub_div]
    · norm_num; ring
  · have v := harmonic_mean (partial_bound oddSq odd_bound) odd_limit
    have pi_ne := Real.pi_ne_zero
    have hv : (4/Real.pi^2)*(Real.pi^2/6) = 2/3 := by field_simp; ring
    rw [hv] at v
    have h := v.sub (scaled v 2 (by decide))
    convert h using 1
    · ext t; rw [mass_weighted,sub_div]
    · norm_num

/-- A per-cutoff lower bound, allowing one whole unit for every candidate integer. -/
theorem exchange_floor (t : ℕ) (ds : Finset ℕ) (h : ds ⊆ Ioc (t/42) (t/37)) :
    (demand t : ℝ) - ((t/37 : ℕ):ℝ) + ((t/42 : ℕ):ℝ) ≤ (demand t : ℝ) - ds.card := by
  have hn : t/42 ≤ t/37 := Nat.div_le_div_left (by decide) (by decide)
  have hc := Finset.card_le_card h
  rw [Nat.card_Ioc] at hc
  have hr : (ds.card : ℝ) ≤ ((t/37 : ℕ):ℝ) - ((t/42 : ℕ):ℝ) := by
    rw [← Nat.cast_sub hn]; exact_mod_cast hc
  linarith

/-- This entire divisor-exchange family leaves more than three percent of the cutoff
eventually, even if every candidate integer could pay a whole positive unit. -/
theorem eventually_three_percent :
    ∀ᶠ t : ℕ in atTop, ∀ ds : Finset ℕ, ds ⊆ Ioc (t/42) (t/37) →
      3/100*(t:ℝ) < (demand t : ℝ)-ds.card := by
  have lim := (unconditional_deficit_density.sub (quot_ratio 37)).add (quot_ratio 42)
  have p : Real.pi^2 < 10 := by
    nlinarith [Real.pi_lt_d2,Real.pi_pos,
      mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0<3.15+Real.pi by positivity)]
  have hp : 1/5 < 2/Real.pi^2 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hlt : (3:ℝ)/100 < 2/Real.pi^2-1/6-(37:ℝ)⁻¹+(42:ℝ)⁻¹ := by
    norm_num at *; linarith
  filter_upwards [(tendsto_order.mp lim).1 _ hlt,eventually_ge_atTop (1:ℕ)] with t ht ht1 ds hd
  have ht' : (0:ℝ)<t := by exact_mod_cast ht1
  change 3/100 < (demand t : ℝ)/t - ((t/37:ℕ):ℝ)/t + ((t/42:ℕ):ℝ)/t at ht
  rw [← sub_div,← add_div,lt_div_iff₀ ht'] at ht
  exact ht.trans_le (exchange_floor t ds hd)

#print axioms harmonic_mean
#print axioms exchange_floor
#print axioms unconditional_deficit_density
#print axioms eventually_three_percent

end
end OuterDensity
