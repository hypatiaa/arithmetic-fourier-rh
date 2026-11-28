import Mathlib

/-! Finite harmonic budgets and disjoint outer exchanges for the untwisted Möbius row. -/
namespace OuterMatching
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def harmonic (k : ℕ) : ℚ := ∑ j ∈ range k, ((j+1 : ℕ) : ℚ)⁻¹
def credit (t q : ℕ) : ℚ := harmonic (t/q) - harmonic (t/(2*q))
def roots (t : ℕ) := (Icc 1 t).filter fun q => q % 2 = 1
def outer (t q : ℕ) : Prop := t < 2*q ∧ q ≤ t

theorem outer_unit {t q : ℕ} (h : outer t q) : credit t q = 1 := by
  obtain ⟨ha,hb⟩ := h
  have hp : 0 < q := by omega
  have h1 : 1 ≤ t/q := Nat.div_pos hb hp
  have h2 : t/q < 2 := (Nat.div_lt_iff_lt_mul hp).mpr ha
  rw [credit, show t/q=1 by omega, Nat.div_eq_of_lt ha]
  norm_num [harmonic]

theorem credit_nonneg (t q : ℕ) : 0 ≤ credit t q := by
  by_cases hz : q=0
  · simp [hz, credit]
  have h : t/(2*q) ≤ t/q := Nat.div_le_div_left (by omega) (by omega)
  exact sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (range_mono h)
    fun i _ _ => by positivity)

theorem third_sign {q : ℕ} (hc : Nat.Coprime 3 q) :
    μ (3*q) = -μ q := by
  rw [isMultiplicative_moebius.2 hc, moebius_apply_prime (by decide : Nat.Prime 3), neg_one_mul]

theorem thirds_credit {t q : ℕ} (h : outer t (3*q)) :
    credit t q = 5/6 ∨ credit t q = 7/12 ∨ credit t q = 47/60 := by
  obtain ⟨ha,hb⟩ := h
  have hp : 0 < q := by omega
  have h3 : 3 ≤ t/q := (Nat.le_div_iff_mul_le hp).mpr hb
  have h6 : t/q < 6 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  rw [credit, Nat.mul_comm 2 q, ← Nat.div_div_eq_div_mul]
  interval_cases hq : t/q <;> norm_num [harmonic, sum_range_succ]

def part (t : ℕ) (s : ℤ) (outside : Bool) : ℚ :=
  ∑ q ∈ roots t, if μ q = s ∧ decide (t < 2*q) = outside then credit t q else 0

def signedRow (t : ℕ) : ℚ := ∑ q ∈ roots t, (μ q : ℚ) * credit t q

theorem signed_partition (t : ℕ) :
    signedRow t = part t 1 true - part t (-1) true + part t 1 false - part t (-1) false := by
  unfold signedRow part
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  have hm := abs_le.mp (abs_moebius_le_one (n:=q))
  have cases : μ q = -1 ∨ μ q = 0 ∨ μ q = 1 := by omega
  rcases cases with h|h|h <;> by_cases ho : t < 2*q <;> simp [h,ho]

def demand (t : ℕ) := part t 1 true - part t (-1) false
def reverseDemand (t : ℕ) := part t (-1) true - part t 1 false
def outerMass (t : ℕ) := part t 1 true + part t (-1) true
def pairedMass (t : ℕ) := outerMass t + part t 1 false + part t (-1) false

theorem signed_deficits (t : ℕ) : demand t - reverseDemand t = signedRow t := by
  rw [signed_partition]; unfold demand reverseDemand; ring

theorem deficit_identity (t : ℕ) :
    demand t = outerMass t + (signedRow t - pairedMass t)/2 := by
  rw [signed_partition]; unfold demand pairedMass outerMass; ring

/-- Every unit spent on matched outer endpoints cancels out of the signed row. -/
theorem after_transfer (t : ℕ) (paid : ℚ) :
    (demand t-paid) - (reverseDemand t-paid) = signedRow t := by
  rw [← signed_deficits]; ring

theorem isolated_lower_bound (t : ℕ) (paid isolated : ℚ)
    (h : isolated ≤ reverseDemand t-paid) :
    isolated + signedRow t ≤ demand t-paid := by
  linarith [after_transfer t paid]

theorem direct_divisor_eq {t a b : ℕ} (ha : outer t a) (hb : outer t b)
    (h : a ∣ b) : a=b := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨ha,_⟩ := ha
  obtain ⟨hb,ht⟩ := hb
  by_cases h1 : k ≤ 1
  · interval_cases k <;> simp_all
  · have := Nat.mul_le_mul_left a (show 2 ≤ k by omega)
    omega

theorem prime_isolated {t p r g : ℕ} (hp : p.Prime) (hop : outer t p) (hor : outer t r)
    (hg : 1 < g) (hgp : g ∣ p) (hgr : g ∣ r) : p=r := by
  obtain h|h := hp.eq_one_or_self_of_dvd g hgp
  · omega
  · exact direct_divisor_eq hop hor (h ▸ hgr)

theorem swap_band {t d : ℕ} (hl : t < 42*d) (hu : 37*d ≤ t) :
    outer t (35*d) ∧ outer t (37*d) ∧ 5*t < 6*(35*d) ∧ 5*t < 6*(37*d) := by
  unfold outer; omega

theorem swap_signs {d : ℕ} (h : Nat.Coprime 35 d) (h' : Nat.Coprime 37 d) :
    μ (35*d) = μ d ∧ μ (37*d) = -μ d := by
  have h35 : μ 35 = 1 := by
    rw [show 35=5*7 by decide, isMultiplicative_moebius.2 (by decide : Nat.Coprime 5 7),
      moebius_apply_prime (by decide : Nat.Prime 5), moebius_apply_prime (by decide : Nat.Prime 7)]
    decide
  rw [isMultiplicative_moebius.2 h, isMultiplicative_moebius.2 h', h35,
    moebius_apply_prime (by decide : Nat.Prime 37)]
  simp

theorem swap_disjoint {d e : ℕ} (hd : Nat.Coprime 37 d) :
    35*d ≠ 37*e := by
  intro he
  have h : 37 ∣ 35*d := ⟨e,he⟩
  rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 37)).mp h with h|h
  · exact (by decide : ¬37 ∣ 35) h
  · exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 37)).mp hd) h

theorem swap_unique {d e : ℕ} (h : 35*d=35*e ∨ 37*d=37*e) : d=e := by omega

/-- Charges one recipient once, and carries the uncovered part to the next recipient. -/
def unpaid (balance : ℚ) : List ℚ → ℚ
  | [] => balance
  | c :: cs => unpaid (balance - min balance c) cs

theorem unpaid_exact (cs : List ℚ) (balance : ℚ) (hb : 0 ≤ balance)
    (hc : ∀ c ∈ cs, 0 ≤ c) : unpaid balance cs = max 0 (balance - cs.sum) := by
  induction cs generalizing balance with
  | nil => simp [unpaid,hb]
  | cons c cs ih =>
    have hcs : ∀ x ∈ cs, 0 ≤ x := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have hs := List.sum_nonneg hcs
    rw [unpaid, ih _ (sub_nonneg.mpr (min_le_left ..)) hcs, List.sum_cons]
    rcases le_total balance c with h|h
    · rw [min_eq_left h, sub_self, zero_sub, max_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_right h]; congr 1; ring

private theorem mu_double (n : ℕ) : μ (2*n) = if n%2=1 then -μ n else 0 := by
  split_ifs with hn
  · rw [isMultiplicative_moebius.2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hn)),
      moebius_apply_prime Nat.prime_two, neg_one_mul]
  · apply moebius_eq_zero_of_not_squarefree
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp h 2 Nat.prime_two ⟨n/2,by omega⟩

theorem harmonic_row (t : ℕ) :
    (∑ n ∈ Icc 1 t, (μ n : ℚ)*harmonic (t/n)) = signedRow t := by
  classical
  let f := fun (n : ℕ) => (μ n : ℚ)*harmonic (t/n)
  let g := fun (n : ℕ) => (μ n : ℚ)*harmonic (t/(2*n))
  have ev : (Icc 1 t).filter (fun n => ¬ n%2=1) =
      (Icc 1 (t/2)).image (fun n => 2*n) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hl,hu⟩,he⟩; exact ⟨n/2,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨k,⟨hl,hu⟩,rfl⟩; omega
  have incl : roots (t/2) ⊆ roots t := by
    intro q h
    simp only [roots,mem_filter,mem_Icc] at h ⊢
    omega
  have extend : ∑ q ∈ roots (t/2), g q = ∑ q ∈ roots t, g q := by
    apply sum_subset incl
    intro q h hn
    simp only [roots,mem_filter,mem_Icc] at h hn
    have hq : t < 2*q := by omega
    simp [g,Nat.div_eq_of_lt hq,harmonic]
  have heven : ∑ n ∈ (Icc 1 t).filter (fun n => ¬ n%2=1), f n = -∑ q ∈ roots t,g q := by
    rw [ev,sum_image (show Function.Injective (fun n : ℕ => 2*n) from
      fun a b h => by dsimp at h; omega).injOn, ← extend,roots,sum_filter,← sum_neg_distrib]
    apply sum_congr rfl
    intro q _
    by_cases h : q%2=1 <;> simp [f,g,mu_double,h]
  change ∑ n ∈ Icc 1 t, f n = _
  rw [← sum_filter_add_sum_filter_not (Icc 1 t) (fun n => n%2=1) f,heven]
  change (∑ n ∈ roots t, f n) + _ = _
  rw [← sub_eq_add_neg, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp [f,g,credit,mul_sub]

theorem swap_cancel (t : ℕ) (ds : Finset ℕ)
    (h : ∀ d ∈ ds, t < 42*d ∧ 37*d ≤ t ∧ Nat.Coprime 35 d ∧ Nat.Coprime 37 d) :
    (∑ d ∈ ds, (μ (35*d) : ℚ)*credit t (35*d)) +
    (∑ d ∈ ds, (μ (37*d) : ℚ)*credit t (37*d)) = 0 := by
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro d hd
  obtain ⟨hl,hu,hc,hc'⟩ := h d hd
  obtain ⟨ha,hb,_,_⟩ := swap_band hl hu
  obtain ⟨hs,hs'⟩ := swap_signs hc hc'
  simp [outer_unit ha,outer_unit hb,hs,hs']

/-- The density computation, with each analytic input displayed in the type. -/
theorem deficit_density
    (hA : Filter.Tendsto (fun t : ℕ => (outerMass t : ℝ)/t) Filter.atTop (nhds (2/Real.pi^2)))
    (hT : Filter.Tendsto (fun t : ℕ => (pairedMass t : ℝ)/t) Filter.atTop (nhds (1/3)))
    (hS : Filter.Tendsto (fun t : ℕ => (signedRow t : ℝ)/t) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t : ℕ => (demand t : ℝ)/t) Filter.atTop (nhds (2/Real.pi^2-1/6)) := by
  have lim := hA.add ((hS.sub hT).div_const 2)
  convert lim using 1
  · ext t
    rw [deficit_identity]
    push_cast
    ring
  · ring

/-- A finite shared-divisor transport with explicit column budgets. Each surviving prime
has its full unit of negative credit. The two outer signs have disjoint support. -/
theorem shared_divisor_floor (t : ℕ) (P N primes : Finset ℕ)
    (creditLeft : ℕ → ℚ) (flow : ℕ → ℕ → ℚ) (hsub : primes ⊆ N)
    (hP : ∀ a ∈ P, outer t a ∧ μ a = 1)
    (hprime : ∀ p ∈ primes, p.Prime ∧ outer t p ∧ creditLeft p = 1)
    (hedge : ∀ a ∈ P, ∀ b ∈ N, flow a b ≠ 0 → ∃ g : ℕ, 1 < g ∧ g ∣ a ∧ g ∣ b)
    (hbudget : ∀ b ∈ N, (∑ a ∈ P, flow a b) ≤ creditLeft b)
    (htotal : ∑ b ∈ N, creditLeft b = reverseDemand t) :
    (primes.card : ℚ) + signedRow t ≤ demand t - ∑ b ∈ N, ∑ a ∈ P, flow a b := by
  apply isolated_lower_bound
  rw [← htotal, ← sum_sub_distrib]
  calc
    (primes.card : ℚ) = ∑ b ∈ primes, (creditLeft b - ∑ a ∈ P, flow a b) := by
      symm
      calc
        _ = ∑ _b ∈ primes, (1 : ℚ) := by
          apply sum_congr rfl
          intro b hb
          obtain ⟨hp,ho,hc⟩ := hprime b hb
          have hz : ∑ a ∈ P, flow a b = 0 := by
            apply sum_eq_zero
            intro a ha
            by_contra hn
            obtain ⟨g,hg,hga,hgb⟩ := hedge a ha b (hsub hb) hn
            obtain ⟨hoa,hs⟩ := hP a ha
            have he := prime_isolated hp ho hoa hg hgb hga
            rw [← he,moebius_apply_prime hp] at hs
            norm_num at hs
          rw [hz,hc,sub_zero]
        _ = _ := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun b hb _ => sub_nonneg.mpr (hbudget b hb))

end OuterMatching
