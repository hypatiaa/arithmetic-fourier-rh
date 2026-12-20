import Generator37
import Coefficients37
import Period37
namespace FVLT.Curve37
open WeierstrassCurve FVLT.BSD
noncomputable section
set_option maxHeartbeats 2000000
def a37 (n : ℕ) : ℝ := coeff n
def D37 : ℝ := ∑' i : ℕ, term a37 (i+1)

theorem interval37 :
    Summable (fun i : ℕ => term a37 (i+1)) ∧ 1/5 < D37 ∧ D37 < 2/5 := by
  obtain ⟨s,l,u⟩ := completeSeries a37 (fun n _ => growth n)
  have total : Summable (fun i : ℕ => term a37 (i+1)) :=
    (summable_nat_add_iff 4).mp s
  have e : D37 = head4 + ∑' i : ℕ, term a37 (i+5) := by
    unfold D37
    rw [← total.sum_add_tsum_nat_add 4]
    congr 1
    norm_num [Finset.sum_range_succ,term,head4,a37,initial.1,initial.2.1,initial.2.2.1,initial.2.2.2]
    ring
  rw [e]
  exact ⟨total,l,u⟩

theorem quotient : 0 < D37 / (omega37 * H P) ∧ D37 / (omega37 * H P) < 2 := by
  have p := periodBound
  have b := HP.1
  have t : 1/5 < omega37 * H P := by nlinarith
  have h : 0 < omega37 * H P := by linarith
  exact ⟨div_pos (by linarith [interval37.2.1]) h,
    (div_lt_iff₀ h).mpr (by linarith [interval37.2.2])⟩

theorem arithmetic {a b h : ℕ} (hb : 0 < b) (hh : 0 < h)
    (rat : D37 * b = omega37 * H P * a)
    (bound : ∀ p : ℕ, p.Prime → 0 ≤ discrepancy a b h p) :
    h = 1 ∧ D37 = omega37 * H P := by
  have p : 0 < omega37 * H P := mul_pos (by linarith [periodBound]) (by linarith [HP.1])
  have bp : (0:ℝ) < b := by positivity
  have ap : 0 < a := by
    by_contra! he
    rw [show a = 0 by omega,Nat.cast_zero,mul_zero] at rat
    exact (mul_pos (by linarith [interval37.2.1] : 0 < D37) bp).ne rat.symm
  have sm : a < 2*b := by
    have ht := mul_lt_mul_of_pos_right ((div_lt_iff₀ p).mp quotient.2) bp
    rw [rat] at ht
    have ht' : (a:ℝ) < 2*b := by apply lt_of_mul_lt_mul_left _ p.le; linarith
    exact_mod_cast ht'
  obtain ⟨one,ab⟩ := smallQuotient ap hb hh sm bound
  rw [ab] at rat
  exact ⟨one,mul_right_cancel₀ bp.ne' rat⟩

/-- The arithmetic inputs concern the chosen model. Identification of h with
    the order of Sha and of the AGM expression with the period is external. -/
theorem reduction :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
    (L 1 = 0 → deriv L 1 = (D37:ℂ) →
      Module.finrank ℤ E.Point = 1 ∧ (∀ Q : E.Point, ∃ n : ℤ, n • P = Q) ∧
      lead L = (D37:ℂ) ∧
      ∀ a b h : ℕ, 0 < b → 0 < h → D37*b = omega37 * H P * a →
        (∀ p : ℕ, p.Prime → 0 ≤ discrepancy a b h p) →
        h = 1 ∧ lead L = ((omega37 * H P : ℝ) : ℂ)) := by
  obtain ⟨L,hL,ha,hr,_,hj⟩ := analyticLeading E
  refine ⟨L,hL,ha,?_⟩
  intro hz hd
  have hn : deriv L 1 ≠ 0 := by
    rw [hd]
    exact_mod_cast (show 0 < D37 by linarith [interval37.2.1]).ne'
  have rank := simpleZero ha hr hz hn
  rw [rank] at hj
  have j : deriv L 1 = lead L := by simpa using hj
  refine ⟨rank,generates rank,j.symm.trans hd,?_⟩
  intro a b h hb hh rat bound
  obtain ⟨h1,d⟩ := arithmetic hb hh rat bound
  exact ⟨h1,j.symm.trans (hd.trans (congrArg Complex.ofReal d))⟩

#print axioms interval37
#print axioms quotient
#print axioms arithmetic
#print axioms reduction
#check reduction
end
end FVLT.Curve37
