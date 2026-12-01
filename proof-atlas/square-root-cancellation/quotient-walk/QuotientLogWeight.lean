import QuotientRepayment

open Finset Filter QuotientPrimeSupply QuotientRepayment

namespace QuotientLogWeight

/-- On a fixed multiplicative interval log(p) differs from log(B) by a bounded
amount. Removing this weight preserves the limit of the normalized sum. -/
theorem remove_log_weight {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hw : Tendsto (fun B : ℕ => ∑ p ∈ familyPrimes B d, Real.log (p : ℝ)/(p : ℝ))
      atTop (nhds c)) :
    Tendsto (fun B : ℕ => Real.log B * reciprocal B d) atTop (nhds c) := by
  let W := fun B : ℕ => ∑ p ∈ familyPrimes B d, Real.log (p : ℝ)/(p : ℝ)
  have hw' : Tendsto W atTop (nhds c) := hw
  have hlog : Tendsto (fun B : ℕ => Real.log (B : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun B : ℕ => Real.log (B : ℝ) - Real.log d) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [hlog.eventually_ge_atTop (x+Real.log d)] with B h
    linarith
  have hinv := tendsto_inv_atTop_zero.comp hg
  have hfac : Tendsto (fun B : ℕ => 1 + Real.log d * (Real.log B - Real.log d)⁻¹)
      atTop (nhds (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := Real.log d)).mul hinv)
  have htop : Tendsto (fun B : ℕ => W B*(1 + Real.log d * (Real.log B - Real.log d)⁻¹))
      atTop (nhds c) := by simpa using hw'.mul hfac
  have both : ∀ᶠ B : ℕ in atTop,
      W B ≤ Real.log B * reciprocal B d ∧
      Real.log B * reciprocal B d ≤ W B*(1 + Real.log d * (Real.log B - Real.log d)⁻¹) := by
    filter_upwards [eventually_ge_atTop (d+1)] with B hB
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdB : (d : ℝ) < B := by exact_mod_cast (show d < B by omega)
    have diff : 0 < Real.log B - Real.log d := sub_pos.mpr (Real.log_lt_log hdpos hdB)
    have lB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
    have bounds (p : ℕ) (hp : p ∈ familyPrimes B d) :
        0 < (p : ℝ) ∧ Real.log (p : ℝ) ≤ Real.log B ∧ Real.log B - Real.log d ≤ Real.log p := by
      obtain ⟨hpp,_,h1,h2⟩ := (mem_familyPrimes (by omega : 0 < d)).1 hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
      have dp : 2*p ≤ d*p := Nat.mul_le_mul_right p hd
      have hpB : p ≤ B := by omega
      have hmul : (B : ℝ) ≤ (d : ℝ)*p := by exact_mod_cast h1.le
      have hl := Real.log_le_log (hdpos.trans hdB) hmul
      rw [Real.log_mul hdpos.ne' hp0.ne'] at hl
      exact ⟨hp0,Real.log_le_log hp0 (by exact_mod_cast hpB),by linarith⟩
    have lowerBound : W B ≤ Real.log B * reciprocal B d := by
      rw [reciprocal, mul_sum]
      exact sum_le_sum fun p hp => by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (bounds p hp).2.1 (by positivity)
    have upperBound : (Real.log B-Real.log d)*reciprocal B d ≤ W B := by
      rw [reciprocal, mul_sum]
      exact sum_le_sum fun p hp => by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (bounds p hp).2.2 (by positivity)
    have mono := mul_le_mul_of_nonneg_left ((le_div_iff₀ diff).mpr (by simpa [mul_comm] using upperBound)) lB
    refine ⟨lowerBound,mono.trans_eq ?_⟩
    field_simp [diff.ne']
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hw' htop (both.mono fun _ h => h.1)
    (both.mono fun _ h => h.2)

end QuotientLogWeight
