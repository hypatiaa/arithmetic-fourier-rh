import PrimeFirst

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace DivisorPair

abbrev AF := ArithmeticFunction ℝ
abbrev I (n : ℕ) := Finset.Ioc 0 n
abbrev mu : AF := (↑ArithmeticFunction.moebius : AF)
abbrev Z : AF := (↑ArithmeticFunction.zeta : AF)
def recip : AF := ⟨fun k => (k : ℝ)⁻¹, by simp⟩
def P (B : ℕ) : AF := ⟨fun k => if k ≤ B then mu k else 0, by simp⟩
def pref (f : AF) (t : ℕ) := ∑ k ∈ I t, f k
def H (n : ℕ) : ℝ := pref recip n
def K (n : ℕ) : ℝ := pref (recip * Z) n
def z2 : ℝ := Real.pi^2/6
def defect (t d : ℕ) := z2 * (t:ℝ)/d - K (t/d)
def A (t : ℕ) := ∑ a ∈ I t.sqrt, mu a * H (t/a)
def V (B : ℕ) := ∑ a ∈ I B, mu a / (a:ℝ)
def diagonal (t : ℕ) := ∑ a ∈ I t.sqrt, mu a ^ 2 * defect t (a*a)
def off (t : ℕ) := ∑ a ∈ I t.sqrt, ∑ b ∈ I t.sqrt,
  if a=b then 0 else mu a * mu b * defect t (a*b)
def R (t : ℕ) := off t - z2*t*(V t.sqrt)^2

theorem H_eq (n : ℕ) : H n = (_root_.harmonic n : ℝ) := by
  change (∑ k ∈ Ioc 0 n, (k:ℝ)⁻¹) = _
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),ih]
    simp [harmonic,sum_range_succ]

theorem K_eq (n : ℕ) : K n = ∑ k ∈ I n, ((n/k : ℕ):ℝ)/(k:ℝ) := by
  rw [K,pref,sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro k _
  simp only [Z,natCoe_apply,← Nat.cast_sum,ArithmeticFunction.sum_Ioc_zeta]
  simp [recip,div_eq_mul_inv,mul_comm]

private lemma cutoff_mul (B t : ℕ) (f : AF) : pref (P B*f) t =
    ∑ a ∈ I B, mu a * pref f (t/a) := by
  rw [pref,sum_Ioc_mul_eq_sum_sum]
  let s := I (min t B)
  trans ∑ a ∈ s, mu a * pref f (t/a)
  · symm
    apply sum_subset_zero_on_sdiff (show s ⊆ I t from Ioc_subset_Ioc_right (min_le_left ..)) _ _
    · intro a ha
      have h := mem_sdiff.mp ha
      have hB : ¬a≤B := fun h' => h.2 (mem_Ioc.mpr ⟨(mem_Ioc.mp h.1).1,le_min (mem_Ioc.mp h.1).2 h'⟩)
      simp [P,hB]
    · intro a ha
      have hb := (mem_Ioc.mp ha).2.trans (min_le_right t B)
      simp [P,hb,pref]
  · apply sum_subset_zero_on_sdiff (show s ⊆ I B from Ioc_subset_Ioc_right (min_le_right ..)) _ _
    · intro a ha
      have h := mem_sdiff.mp ha
      have ht : t<a := lt_of_not_ge fun h' => h.2 (mem_Ioc.mpr ⟨(mem_Ioc.mp h.1).1,le_min h' (mem_Ioc.mp h.1).2⟩)
      simp [Nat.div_eq_of_lt ht,pref,I]
    · simp

private lemma vanishes_mul {f g : AF} {n : ℕ} (h : ∀ k ≤ n, f k = 0) : (f*g) n=0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  simp [h _ (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp))]

private lemma inverse_error (B : ℕ) (k : ℕ) (hk : k≤B) : (1 - P B*Z : AF) k = 0 := by
  have inv : mu*Z=1 := coe_moebius_mul_coe_zeta
  have eqm : (P B*Z) k=(mu*Z) k := by
    simp only [ArithmeticFunction.mul_apply]
    apply sum_congr rfl
    intro p hp
    have h := (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).trans hk
    simp [P,h]
  change (1:AF) k - (P B*Z) k = 0
  rw [eqm,inv,sub_self]

private lemma truncated (t n : ℕ) (hn : n≤t) :
    (mu*recip) n = ((P t.sqrt*recip)+(P t.sqrt*recip) -
      P t.sqrt*(P t.sqrt*(recip*Z))) n := by
  let B := t.sqrt
  let e : AF := 1-P B*Z
  have he (j : ℕ) (hj : j≤t) : (e*e) j=0 := by
    rw [ArithmeticFunction.mul_apply]
    apply sum_eq_zero
    intro p hp
    have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hl := Nat.lt_succ_sqrt t
    by_cases ha : p.1≤B
    · simp [e,inverse_error B _ ha]
    · have hb : p.2≤B := by
        by_contra! hbad
        have hh := Nat.mul_le_mul (show B+1≤p.1 by omega) (show B+1≤p.2 by omega)
        dsimp [B] at hh
        exact (not_le_of_gt hl) (hh.trans (h.le.trans hj))
      simp [e,inverse_error B _ hb]
  have hzero := vanishes_mul (n:=n) (g:=mu*recip) (fun k hk => he k (hk.trans hn))
  have inv : mu*Z=1 := coe_moebius_mul_coe_zeta
  have alg : e*e*(mu*recip) = mu*recip -
      (P B*recip+P B*recip - P B*(P B*(recip*Z))) := by
    dsimp [e]
    linear_combination (P B*P B*recip*Z - 2*P B*recip) * inv
  rw [alg] at hzero
  exact sub_eq_zero.mp hzero

theorem harmonic_pair (t : ℕ) :
    pref (mu*recip) t = 2*A t - ∑ a ∈ I t.sqrt, ∑ b ∈ I t.sqrt,
      mu a * mu b * K (t/(a*b)) := by
  unfold pref
  simp_rw [sum_congr rfl (fun n (hn : n ∈ I t) => truncated t n (mem_Ioc.mp hn).2)]
  change (∑ n ∈ I t, ((P t.sqrt*recip) n + (P t.sqrt*recip) n - (P t.sqrt*(P t.sqrt*(recip*Z))) n)) = _
  rw [sum_sub_distrib,sum_add_distrib]
  change pref _ t + pref _ t - pref _ t = _
  rw [cutoff_mul,cutoff_mul]
  simp_rw [cutoff_mul,mul_sum, ← mul_assoc,Nat.div_div_eq_div_mul]
  unfold A H K
  ring

open private OuterDensity.harmonic_Icc from OuterDensity
theorem row_eq (t : ℕ) : (OuterMatching.signedRow t : ℝ) = pref (mu*recip) t := by
  rw [← OuterMatching.harmonic_row, pref,sum_Ioc_mul_eq_sum_sum]
  push_cast
  apply sum_congr rfl
  intro n _
  rw [OuterDensity.harmonic_Icc]
  rfl

theorem divisor_pair_identity (t : ℕ) :
    (OuterMatching.signedRow t : ℝ) = 2*A t + diagonal t + R t := by
  rw [row_eq,harmonic_pair]
  have hdiag : diagonal t + off t =
      ∑ a ∈ I t.sqrt, ∑ b ∈ I t.sqrt, mu a*mu b*defect t (a*b) := by
    unfold diagonal off
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    conv_rhs => rw [← sum_erase_add _ _ ha]
    conv_lhs => arg 2; rw [← sum_erase_add _ _ ha]
    simp only [ite_true,add_zero,pow_two]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro b hb
    simp [(ne_of_mem_erase hb).symm]
  have hs : z2*t * (V t.sqrt)^2 = ∑ a ∈ I t.sqrt, ∑ b ∈ I t.sqrt,
      mu a * mu b * (z2*(t:ℝ)/(↑(a*b):ℝ)) := by
    simp only [V,sq,sum_mul,mul_sum,Nat.cast_mul]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  unfold R
  rw [show 2*A t + diagonal t + (off t - z2*t*(V t.sqrt)^2) =
    2*A t + (diagonal t + off t) - z2*t*(V t.sqrt)^2 by ring,hdiag,hs]
  simp only [defect,mul_sub, sum_sub_distrib]
  ring
end DivisorPair
