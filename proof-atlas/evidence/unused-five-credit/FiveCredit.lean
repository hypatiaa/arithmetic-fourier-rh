import PrimeOffsets
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open private PrimeOffsets.entry PrimeOffsets.masked from PrimeOffsets
noncomputable section

namespace FiveCredit
open DivisorPair PrimeOffsets

/-- A column with a prime cofactor coprime to the squarefree core. -/
def hasCore (s n : ℕ) : Prop := s ∣ n ∧ (n/s).Prime ∧ s.Coprime (n/s)
instance (s n : ℕ) : Decidable (hasCore s n) := by unfold hasCore; infer_instance

def columns (t : ℕ) := (I t.sqrt).filter fun n =>
  t.sqrt < 2*n ∧ (hasCore 35 n ∨ hasCore 210 n)

private lemma cofactor_eq {s n : ℕ} (h : hasCore s n) : s*(n/s)=n :=
  Nat.mul_div_cancel' h.1

theorem disjoint_cores (n : ℕ) : ¬(hasCore 35 n ∧ hasCore 210 n) := by
  rintro ⟨h,k⟩
  have a := cofactor_eq h
  have b := cofactor_eq k
  have dv : 6 ∣ n/35 := ⟨n/210, by omega⟩
  rcases (Nat.dvd_prime h.2.1).mp dv with e|e
  · omega
  · have := k.2.1.two_le
    omega

private lemma mu_core {s : ℕ} (hs : s=35 ∨ s=210) : (μ s : ℤ)=1 := by
  have h35 : (μ 35 : ℤ)=1 := by
    rw [show 35=5*7 by decide,isMultiplicative_moebius.2 (by decide : Nat.Coprime 5 7),
      moebius_apply_prime (by decide : Nat.Prime 5),moebius_apply_prime (by decide : Nat.Prime 7)]
    norm_num
  rcases hs with rfl|rfl
  · exact h35
  · rw [show 210=6*35 by decide,isMultiplicative_moebius.2 (by decide : Nat.Coprime 6 35), h35,
        show 6=2*3 by decide,isMultiplicative_moebius.2 (by decide : Nat.Coprime 2 3),
        moebius_apply_prime (by decide : Nat.Prime 2),moebius_apply_prime (by decide : Nat.Prime 3)]
    norm_num

private lemma column_info {t n : ℕ} (hn : n∈columns t) :
    (μ n : ℤ) = -1 ∧ ¬n.Prime := by
  obtain ⟨s,hs,h⟩ : ∃ s : ℕ, (s=35 ∨ s=210) ∧ hasCore s n := by
    rcases (mem_filter.mp hn).2.2 with h|h
    · exact ⟨35,Or.inl rfl,h⟩
    · exact ⟨210,Or.inr rfl,h⟩
  have eq := cofactor_eq h
  constructor
  · calc
      (μ n : ℤ) = μ (s*(n/s)) := congrArg (fun k => (μ k : ℤ)) eq.symm
      _ = -1 := by rw [isMultiplicative_moebius.2 h.2.2,mu_core hs,moebius_apply_prime h.2.1]; norm_num
  · intro pr
    rcases (Nat.dvd_prime pr).mp h.1 with e|e
    · rcases hs with h|h <;> omega
    · have := h.2.1.two_le
      rcases hs with rfl|rfl <;> omega

/-- Each selected ordered pair is positive, primitive, off the diagonal and outside the prior debit and credit sets. -/
theorem selected_pair {t p n : ℕ} (hp : p∈upperPrimes t) (hn : n∈columns t) :
    p.Coprime n ∧ mu p * mu n = 1 ∧ p≠n ∧ n∉upperPrimes t ∧ n∉semiprimes235 t := by
  obtain ⟨_,pr,hp2⟩ := mem_filter.mp hp
  obtain ⟨hmu,hnot⟩ := column_info hn
  obtain ⟨hI,_,_⟩ := mem_filter.mp hn
  have ne : p≠n := fun e => hnot (e ▸ pr)
  refine ⟨pr.coprime_iff_not_dvd.mpr ?_,?_,ne,fun h => hnot (mem_filter.mp h).2.1,?_⟩
  · rintro ⟨k,hk⟩
    have bound := (mem_Ioc.mp hI).2
    have pos := (mem_Ioc.mp hI).1
    have small : k<2 := by
      by_contra! hh
      have := Nat.mul_le_mul_left p hh
      omega
    interval_cases k <;> simp_all
  · simp [mu,moebius_apply_prime pr,hmu]
  · intro h
    have wrong := (payer_sign hp (mem_filter.mp h).1).2.1
    norm_num [mu,moebius_apply_prime pr,hmu] at wrong

def newDemand (t p : ℕ) := ∑ n ∈ columns t, defect t (p*n)
def rowNet (t p : ℕ) := demand t p + newDemand t p -
  ∑ n ∈ semiprimes235 t, defect t (p*n)

/-- The signed off-diagonal sum on the complement of all booked ordered pairs. -/
def remainderPairs (t : ℕ) := ∑ p ∈ I t.sqrt, ∑ n ∈ I t.sqrt,
  if p∈upperPrimes t ∧ (n∈upperPrimes t ∨ n∈semiprimes235 t ∨ n∈columns t)
  then 0 else PrimeOffsets.entry t p n

private lemma extract_new (t : ℕ) : outside t (semiprimes235 t) =
    remainderPairs t + ∑ p ∈ upperPrimes t, newDemand t p := by
  unfold outside remainderPairs newDemand
  rw [← PrimeOffsets.masked _ _ (show upperPrimes t ⊆ I t.sqrt from filter_subset _ _), ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hp : p∈upperPrimes t
  · simp only [hp,true_and,ite_true]
    rw [← PrimeOffsets.masked _ _ (show columns t ⊆ I t.sqrt from filter_subset _ _), ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hn : n∈columns t
    · obtain ⟨_,sgn,ne,no,ns⟩ := selected_pair hp hn
      change ((μ p : ℤ):ℝ)*((μ n : ℤ):ℝ)=1 at sgn
      simp [hn,no,ns,PrimeOffsets.entry,ne,sgn]
    · simp [hn]
  · simp [hp]

theorem full_balance (t : ℕ) : R t = remainderPairs t - z2*t*(V t.sqrt)^2 +
    ∑ p ∈ upperPrimes t, rowNet t p := by
  rw [full_remainder_split t (semiprimes235 t) (filter_subset _ _),extract_new]
  unfold rowNet
  simp only [add_sub_right_comm (demand t _) (newDemand t _) _, sum_add_distrib]
  ring

/-- Fractional spending cannot change the signed full remainder. -/
theorem unpaid_less_unused (t : ℕ) :
    R t = remainderPairs t - z2*t*(V t.sqrt)^2 +
      (∑ p ∈ upperPrimes t, max 0 (rowNet t p)) -
      ∑ p ∈ upperPrimes t, max 0 (-rowNet t p) := by
  rw [full_balance,add_sub_assoc,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  rcases le_total 0 (rowNet t p) with h|h <;> grind

/-- The leading reciprocal moment cancels for exactly these five cores and the prime column. -/
theorem first_coefficient : (1/2+1/3+1/5 : ℝ) = 1+1/35+1/210 := by norm_num

/-- Sign of the next coefficient in the written partial-summation argument. -/
theorem second_coefficient_pos : 0 < Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 -
    Real.log 35 / 35 - Real.log 210 / 210 := by
  have l35 : Real.log 35 = Real.log 5 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have l210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 35 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have l7 : Real.log 7 ≤ 3 * Real.log 2 := by
    calc
      Real.log 7 ≤ Real.log ((2:ℝ)^3) := Real.log_le_log (by norm_num) (by norm_num)
      _ = _ := by rw [Real.log_pow]; norm_num
  linarith [Real.log_pos (by norm_num : (1:ℝ)<2),Real.log_pos (by norm_num : (1:ℝ)<3),
    Real.log_pos (by norm_num : (1:ℝ)<5)]

def upperSqrt (f : ℕ → ℝ) : Prop := ∃ C : ℝ, 0≤C ∧ ∀ t, f t ≤ C*(t.sqrt:ℝ)

/-- Exactly the missing one-sided estimate, expressed in either coordinate system. -/
theorem full_upper_iff_signed_row :
    upperSqrt R ↔ upperSqrt (fun t => (OuterMatching.signedRow t : ℝ)) := by
  obtain ⟨a,ha,hA⟩ := A_sqrt
  constructor <;> rintro ⟨c,hc,h⟩
  · refine ⟨c+2*a+9,by positivity,fun t => ?_⟩
    have eq := divisor_pair_identity t
    have d := diagonal_sqrt t
    have b := (abs_le.mp (hA t)).2
    nlinarith [h t]
  · refine ⟨c+2*a,by positivity,fun t => ?_⟩
    have eq := divisor_pair_identity t
    have d := diagonal_sqrt t
    have b := (abs_le.mp (hA t)).1
    nlinarith [h t]

end FiveCredit
