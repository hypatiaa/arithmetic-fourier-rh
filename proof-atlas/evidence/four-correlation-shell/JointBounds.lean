import FourJoint
import StripHarmonic
open Finset Filter
open private HardPair.SquareShell.in_shell from SquareShell
open private HardPair.Downstream.sqrt_le_power from Downstream
noncomputable section
namespace FourJoint
open DivisorPair HardPair.ShellRamp QuadraticBridge

theorem harmonic_agrees (t : ℕ) : harm t = FourHarmonic.harmonicPart t := by
  unfold harm FourRows.harmonicRow FourHarmonic.harmonicPart
  apply sum_congr rfl
  intro a _
  simp only [Nat.div_div_eq_div_mul,Nat.mul_comm a 2,Nat.mul_comm a 3]

theorem joint_lower : ∃ a C L : ℝ, 0<a ∧ 0≤C ∧ 0≤L ∧ ∀ t : ℕ, 2000≤t.sqrt →
    -(C*t*Real.exp (-a*Real.sqrt (Real.log t)) + L*(t.sqrt:ℝ)) ≤ joint t := by
  obtain ⟨a,C,L,ha,hC,hL,h⟩ := full_lower
  obtain ⟨K,hK,harmB⟩ := FourHarmonic.harmonic_sqrt
  refine ⟨a,C,L+2*K,ha,hC,by positivity,fun t ht => ?_⟩
  have e := (abs_le.mp (harmB t)).2
  rw [← harmonic_agrees] at e
  linarith [h t ht]

/-- Absorb the finite initial segment into the square-root allowance. -/
theorem joint_lower_all : ∃ a C L : ℝ, 0<a ∧ 0≤C ∧ 0≤L ∧ ∀ t : ℕ,
    -(C*t*Real.exp (-a*Real.sqrt (Real.log t)) + L*(1+(t.sqrt:ℝ))) ≤ joint t := by
  obtain ⟨a,C,L,ha,hC,hL,h⟩ := joint_lower
  let F := ∑ n ∈ range (2000*2000), |joint n|
  have pos : 0≤F := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨a,C,L+F,ha,hC,by positivity,fun t => ?_⟩
  by_cases big : 2000≤t.sqrt
  · nlinarith [h t big,mul_nonneg pos (Nat.cast_nonneg (α:=ℝ) t.sqrt)]
  · have small : t<2000*2000 := (Nat.sqrt_lt.mp (lt_of_not_ge big))
    have v : |joint t|≤F := single_le_sum (f:=fun n => |joint n|) (fun _ _ => abs_nonneg _) (mem_range.mpr small)
    have e : 0≤C*t*Real.exp (-a*Real.sqrt (Real.log t)) := by positivity
    nlinarith [(neg_abs_le (joint t)),mul_nonneg (add_nonneg hL pos) (Nat.cast_nonneg (α:=ℝ) t.sqrt)]

def jointMean (B : ℕ) := (∑ h ∈ range (2*B+1), joint (B*B+h)) / ((2*B+1:ℕ):ℝ)

theorem mean_error : ∃ K : ℝ, 0≤K ∧ ∀ B : ℕ, 2000≤B →
    |jointMean B + negMean B|≤K*B := by
  obtain ⟨c,hc,h⟩ := FourHarmonic.harmonic_sqrt
  refine ⟨9+2*c,by positivity,fun B hB => ?_⟩
  have point (i : ℕ) (hi : i∈range (2*B+1)) :
      |joint (B*B+i)-Q (B*B+i)|≤(9+2*c)*B := by
    let t := B*B+i
    have sz : t.sqrt=B := HardPair.SquareShell.in_shell B i hi
    have j := joint_identity (t:=t) (by omega)
    have q := full_signed_identity t
    have d := diagonal_sqrt t
    have hc' := abs_le.mp (h t)
    rw [← harmonic_agrees,sz] at hc'
    rw [sz] at d
    change |joint t-Q t|≤_
    apply abs_le.mpr
    constructor <;> linarith [hc'.1,hc'.2,d.1,d.2]
  have sums := (abs_sum_le_sum_abs (fun i => joint (B*B+i)-Q (B*B+i)) (range (2*B+1))).trans
    (sum_le_sum (fun i hi => point i hi))
  have pos : (0:ℝ)<((2*B+1:ℕ):ℝ) := by positivity
  unfold jointMean negMean
  rw [← full_shell_sum, ← add_div, ← sub_eq_add_neg, ← sum_sub_distrib,abs_div,abs_of_pos pos]
  apply (div_le_iff₀ pos).mpr
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm ((2*B+1:ℕ):ℝ)] using sums

def lowerMean (θ : ℝ) := ∃ C : ℝ, 0≤C ∧ ∀ᶠ B : ℕ in atTop,
  -jointMean B ≤ C*((B*B:ℕ):ℝ)^θ

theorem joint_mean_iff {θ : ℝ} (hθ : 1/2≤θ) : lowerMean θ ↔ meanLower θ := by
  obtain ⟨K,hK,h⟩ := mean_error
  have scale (B : ℕ) (b : 2000≤B) : (B:ℝ)≤((B*B:ℕ):ℝ)^θ := by
    have e := HardPair.Downstream.sqrt_le_power (t:=B*B) (by nlinarith) hθ
    simpa only [Nat.sqrt_eq] using e
  constructor <;> rintro ⟨C,hC,hc⟩ <;> refine ⟨C+K,by positivity,?_⟩
  · filter_upwards [hc,eventually_ge_atTop 2000] with B hb b
    have err := (abs_le.mp (h B b)).2
    nlinarith [mul_le_mul_of_nonneg_left (scale B b) hK]
  · filter_upwards [hc,eventually_ge_atTop 2000] with B hb b
    have err := (abs_le.mp (h B b)).1
    nlinarith [mul_le_mul_of_nonneg_left (scale B b) hK]

theorem joint_mean_iff_RH :
    (∀ ε : ℝ, 0<ε → lowerMean (1/2+ε)) ↔ RiemannHypothesis := by
  rw [← mean_lower_iff_RH]
  exact forall_congr' (fun ε => forall_congr' (fun h => joint_mean_iff (by linarith)))

end FourJoint
