import PrimeFibre
open Finset
open RHConnections.ArithmeticFourierInversion RHConnections.MertensCriterion
noncomputable section
namespace SecondTransfer.MobiusStrip
open DivisorPair OuterPayment PrimeFibre

def cut (x : ℕ) := 39*x/40
def strip (x : ℕ) := Ioc (cut x) x
def imbalance (x : ℕ) := ∑ a ∈ strip x, mu a

theorem difference (x : ℕ) : imbalance x = M x - M (cut x) := by
  have e := sum_Ioc_consecutive (fun k => mu k) (Nat.zero_le (cut x))
    (show cut x ≤ x by unfold cut; omega)
  unfold M imbalance strip
  change (∑ a ∈ Ioc (cut x) x,mu a) = (∑ a ∈ Ioc 0 x,mu a) - ∑ a ∈ Ioc 0 (cut x),mu a
  linarith

def block (x : ℕ) := weighted (strip x) (strip x)
  (compress (4*x/2) (compress (4*x) (fun i j => K (16*(x*x)/(i*j)))))

/-- Every actual Möbius pair in this strip has the same negative restored coefficient. -/
theorem strip_identity (x : ℕ) : block x = PrimeFibre.h*(imbalance x)^2 := by
  have coord {a} (ha : a∈strip x) : core (4*x) a ∧ 39*x<40*a := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp ha
    unfold cut at lo
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  have e {a b} (ha : a∈strip x) (hb : b∈strip x) :
      16*(x*x)/(a*b)=16 := by
    obtain ⟨_,al⟩ := coord ha
    obtain ⟨_,bl⟩ := coord hb
    have ap : 0<a := by omega
    have bp : 0<b := by omega
    have big := Nat.mul_lt_mul_of_lt_of_le al bl.le (by omega : 0<40*b)
    have small := Nat.mul_le_mul (mem_Ioc.mp ha).2 (mem_Ioc.mp hb).2
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos ap bp)).mpr
      nlinarith
    · apply (Nat.le_div_iff_mul_le (Nat.mul_pos ap bp)).mpr
      nlinarith
  unfold block weighted
  calc
    _ = ∑ a ∈ strip x, mu a * ∑ b ∈ strip x, mu b * PrimeFibre.h := by
      apply sum_congr rfl
      intro a ha
      congr 1
      apply sum_congr rfl
      intro b hb
      rw [restored_entry (coord ha).1 (coord hb).1 (e ha hb)]
    _ = _ := by simp only [imbalance,sq,← sum_mul]; ring

/-- A fixed-ratio Möbius increment and the full Mertens sum have the same power-bound threshold. -/
theorem increment_iff {a : ℝ} (ha : 0<a) : NaturalPowerBound imbalance a ↔ NaturalPowerBound M a := by
  let q : ℝ := (39/40:ℝ)^a
  have hq : 0≤q := by positivity
  have ltq : q<1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have contract (n : ℕ) : ((cut n:ℕ):ℝ)^a ≤ q*(n:ℝ)^a := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤39/40) (Nat.cast_nonneg n)]; apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ ha.le
    have b := Nat.div_mul_le_self (39*n) 40
    change ((39*n/40:ℕ):ℝ) ≤ 39/40*(n:ℝ)
    have br : ((39*n/40:ℕ):ℝ)*40 ≤ 39*(n:ℝ) := by exact_mod_cast b
    linarith
  constructor
  · rintro ⟨C,hC,hh⟩
    let A := C/(1-q)
    have hA : 0≤A := div_nonneg hC (by linarith)
    have Aeq : A*(1-q)=C := div_mul_cancel₀ _ (by linarith)
    refine ⟨A,hA,?_⟩
    have bound (n : ℕ) : |M n|≤A*(n:ℝ)^a := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n=0
        · subst n
          simp [M,Real.zero_rpow ha.ne']
        have lt : cut n<n := by unfold cut; omega
        have v := (abs_sub_le (M n) (M (cut n)) 0)
        simp only [sub_zero] at v
        have i := hh n (by omega)
        rw [difference] at i
        have prev := ih (cut n) lt
        have z := mul_le_mul_of_nonneg_left (contract n) hA
        nlinarith [congrArg (fun z : ℝ => z*(n:ℝ)^a) Aeq]
    exact fun n _ => bound n
  · rintro ⟨C,hC,h⟩
    refine ⟨2*C,by positivity,fun n hn => ?_⟩
    have prev : |M (cut n)| ≤ C*((cut n:ℕ):ℝ)^a := by
      by_cases he : cut n=0
      · simp [he,M,Real.zero_rpow ha.ne']
      exact h _ (by omega)
    rw [difference]
    have d := abs_sub (M n) (M (cut n))
    have cutle : cut n≤n := by unfold cut; omega
    have p := Real.rpow_le_rpow (Nat.cast_nonneg _) (show ((cut n:ℕ):ℝ)≤n by exact_mod_cast cutle) ha.le
    linarith [h n hn,mul_le_mul_of_nonneg_left p hC]

theorem increment_bounds_iff_RH :
    (∀ ε : ℝ, 0<ε → NaturalPowerBound imbalance (1/2+ε)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply riemannHypothesis_of_mertens
    apply mertensCancellation_of_natural_power_bounds
    exact fun ε pos => (increment_iff (by linarith : 0<1/2+ε)).mp (h ε pos)
  · intro rh ε pos
    exact (increment_iff (by linarith : 0<1/2+ε)).mpr (natural_mertens_bounds_of_RH rh ε pos)

end SecondTransfer.MobiusStrip
