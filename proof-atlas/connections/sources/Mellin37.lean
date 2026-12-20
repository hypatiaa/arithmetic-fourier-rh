import Enclose37
namespace FVLT.Curve37
open Real Filter
noncomputable section
set_option maxHeartbeats 2000000
def lower (n : ℕ) : ℝ := (35/100:ℝ)^n / (104/100*n+1)
def upper (n : ℕ) : ℝ :=
  ((36/100:ℝ)^n / (103/100*n) + (36/100:ℝ)^n / (103/100*n+2))/2

theorem tight (n : ℕ) (hn : 0 < n) :
    lower n ≤ E1 (c37*n) ∧ E1 (c37*n) ≤ upper n := by
  have hp : 0 < c37 := by linarith [scale]
  have hn' : (0:ℝ)<n := by positivity
  have a : 103/100*n ≤ c37*n := by gcongr; exact scaleBox.1.le
  have b : c37*n ≤ 104/100*n := by gcongr; exact scaleBox.2.le
  have l := enclose (show 0 < c37*n by positivity)
  rw [← neg_mul,mul_comm (-c37),Real.exp_nat_mul] at l
  constructor
  · apply le_trans _ l.1
    unfold lower
    gcongr
    exact decayBox.1.le
  · apply l.2.trans
    unfold upper
    gcongr <;> exact decayBox.2.le

def head4 := 2*E1 c37 - 2*E1 (c37*2) - 2*E1 (c37*3) + E1 (c37*4)

theorem firstFour : 22/100 < head4 ∧ head4 < 38/100 := by
  have u := tight 1 (by decide)
  have v := tight 2 (by decide)
  have w := tight 3 (by decide)
  have z := tight 4 (by decide)
  norm_num [lower,upper] at u v w z
  unfold head4
  constructor <;> linarith

theorem remainder (a : ℕ → ℝ) (ha : ∀ n ≥ 5, |a n| ≤ (n:ℝ)^2) (i : ℕ) :
    |term a (i+5)| ≤ (2*(36/100:ℝ)^5)*(36/100)^i := by
  let n := i+5
  have hp : (0:ℝ)<n := by unfold n; positivity
  have h : (n:ℝ) ≤ c37*n := le_mul_of_one_le_left hp.le scale.le
  obtain ⟨lo,hi⟩ := integralBound (hp.trans_le h)
  have he : exp (-(c37*n)) ≤ (36/100:ℝ)^n := by
    rw [← neg_mul,mul_comm (-c37),Real.exp_nat_mul]
    gcongr
    exact decayBox.2.le
  have hE := hi.trans ((div_le_div_of_nonneg_left (exp_pos _).le hp h).trans (div_le_div_of_nonneg_right he hp.le))
  have han := ha n (by unfold n; omega)
  change |term a n| ≤ _
  rw [term,abs_mul,abs_div,abs_mul,abs_of_nonneg lo,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*(n:ℝ)^2/n * ((36/100:ℝ)^n/n) := by gcongr
    _ = 2*(36/100:ℝ)^n := by field_simp
    _ = _ := by unfold n; rw [pow_add]; ring

theorem completeSeries (a : ℕ → ℝ) (ha : ∀ n ≥ 5, |a n| ≤ (n:ℝ)^2) :
    let f := fun i => term a (i+5)
    Summable f ∧ 1/5 < head4 + ∑' i, f i ∧ head4 + (∑' i, f i) < 2/5 := by
  intro f
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 36/100)
    (by norm_num)).mul_left (2*(36/100:ℝ)^5)
  have hs : Summable f := Summable.of_norm_bounded geom.summable
    (fun i => by rw [Real.norm_eq_abs]; exact remainder a ha i)
  have top := hasSum_le (fun i => (abs_le.mp (remainder a ha i)).2) hs.hasSum geom
  have bot := hasSum_le (fun i => (abs_le.mp (remainder a ha i)).1) geom.neg hs.hasSum
  exact ⟨hs,by linarith [firstFour.1],by linarith [firstFour.2]⟩

#print axioms firstFour
#print axioms completeSeries
end
end FVLT.Curve37
