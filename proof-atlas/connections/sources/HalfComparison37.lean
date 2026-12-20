import HalfWindow37
namespace FVLT.Curve37
open WeierstrassCurve FVLT.BSD
noncomputable section

theorem twiceDvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (two : -1 ≤ discrepancy a b shaOrder 2)
    (odd : ∀ p : ℕ, p.Prime → p ≠ 2 → 0 ≤ discrepancy a b shaOrder p) :
    b*shaOrder ∣ 2*a := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.mul_pos hb shaPos).ne'
    (Nat.mul_pos (by decide : 0 < 2) ha).ne').mp
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,
    padicValNat.mul hb.ne' shaPos.ne',padicValNat.mul (by decide : 2 ≠ 0) ha.ne']
  by_cases h : p = 2
  · subst p
    have v : padicValNat 2 2 = 1 := by norm_num
    unfold discrepancy at two
    omega
  · have t := odd p hp h
    unfold discrepancy at t
    omega

theorem halfComparison {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L)
    (par : ¬ 2 ∣ shaOrder) {a b : ℕ} (hb : 0 < b)
    (rat : normalized L * b = a)
    (two : -1 ≤ discrepancy a b shaOrder 2)
    (odd : ∀ p : ℕ, p.Prime → p ≠ 2 → 0 ≤ discrepancy a b shaOrder p) :
    shaOrder = 1 ∧ lead L =
      ((neronPeriod * regulator * shaOrder * T / (torsionOrder:ℝ)^2 : ℝ):ℂ) := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have ha : 0 < a := by
    have t := mul_pos (normalizedInterval hc hd).1 bp
    rw [rat] at t
    exact_mod_cast t
  obtain ⟨k,hk⟩ := twiceDvd ha hb two odd
  refine halfFinish hc hd par ⟨k,?_⟩
  apply mul_right_cancel₀ bp.ne'
  rw [mul_assoc,rat]
  have t : (2:ℝ)*a = b*shaOrder*k := by exact_mod_cast hk
  push_cast
  rw [t]
  ring

#print axioms halfComparison
end
end FVLT.Curve37
