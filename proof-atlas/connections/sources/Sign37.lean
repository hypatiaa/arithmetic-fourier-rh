import LogKernel37
namespace FVLT.Curve37
open Real
noncomputable section
set_option maxHeartbeats 1200000

def plainTerm (n : ℕ) := a37 n/n * exp (-c37)^n
def mass37 := ∑' i : ℕ, plainTerm (i+1)

theorem massPositive : Summable (fun i : ℕ => plainTerm (i+1)) ∧ 0 < mass37 := by
  have aux (i : ℕ) : ((i:ℝ)+5) ≤ 5*2^i := by
    induction i with
    | zero => norm_num
    | succ i ih => rw [pow_succ]; push_cast; linarith [(show (0:ℝ) ≤ i by positivity)]
  have b (i : ℕ) : |plainTerm (i+5)| ≤ 5*(36/100:ℝ)^5*(72/100)^i := by
    let n := i+5
    have p : (0:ℝ)<n := by unfold n; positivity
    change |plainTerm n| ≤ _
    rw [plainTerm,abs_mul,abs_div,abs_of_pos p,abs_of_pos (by positivity : 0 < exp (-c37)^n)]
    calc
      _ ≤ (n:ℝ)^2 / n * (36/100)^n := by
        have j : |a37 n| ≤ (n:ℝ)^2 := growth n
        gcongr; exact decayBox.2.le
      _ = (i+5:ℝ) * ((36/100)^i*(36/100)^5) := by
        rw [sq,mul_div_cancel_right₀ _ p.ne']
        unfold n
        rw [pow_add]; push_cast; rfl
      _ ≤ (5*2^i)*((36/100:ℝ)^i*(36/100)^5) := by gcongr; exact aux i
      _ = _ := by rw [show (72/100:ℝ)=2*(36/100) by norm_num,mul_pow]; ring
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 72/100)
    (by norm_num)).mul_left (5*(36/100:ℝ)^5)
  have sm : Summable (fun i : ℕ => plainTerm (i+5)) :=
    Summable.of_norm_bounded geom.summable (fun i => by rw [Real.norm_eq_abs]; exact b i)
  have bot := hasSum_le (fun i => (abs_le.mp (b i)).1) geom.neg sm.hasSum
  have total : Summable (fun i : ℕ => plainTerm (i+1)) := (summable_nat_add_iff 4).mp sm
  refine ⟨total,?_⟩
  unfold mass37
  rw [← total.sum_add_tsum_nat_add 4]
  have low : (14/100:ℝ) < ∑ i ∈ Finset.range 4, plainTerm (i+1) := by
    norm_num [Finset.sum_range_succ,plainTerm,a37,initial.1,initial.2.1,initial.2.2.1,initial.2.2.2]
    have d (k : ℕ) : exp (-c37)^k ≤ (36/100:ℝ)^k := by gcongr; exact decayBox.2.le
    linarith [d 2,d 3,decayBox.1,show 0 < exp (-c37)^4 by positivity]
  change _ + (∑' i : ℕ, plainTerm (i+5)) > 0
  linarith
#print axioms massPositive
end
end FVLT.Curve37
