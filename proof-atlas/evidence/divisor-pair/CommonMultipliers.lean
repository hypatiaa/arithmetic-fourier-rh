import DivisorPairBounds
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace DivisorPair

/-- One orientation of a reduced pair. The common multiplier is charged once. -/
def commonWeight (t i j : ℕ) : ℝ :=
  ∑ g ∈ I (t.sqrt/j), if g.Coprime (i*j) then
    mu g ^ 2 * defect t ((g*i)*(g*j)) else 0

/-- Recover the signed contribution along a primitive ray. For coprime i,j the
multiplier g is the gcd of the two endpoints. The algebra also holds without that restriction. -/
theorem common_fiber (t i j : ℕ) :
    (∑ g ∈ I (t.sqrt/j), mu (g*i)*mu (g*j)*defect t ((g*i)*(g*j))) =
      mu i * mu j * commonWeight t i j := by
  unfold commonWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  have zero (k : ℕ) (bad : ¬g.Coprime k) : mu (g*k)=0 := by
    have ns : ¬Squarefree (g*k) := fun h => bad (Nat.squarefree_mul_iff.mp h).1
    simp [mu,moebius_eq_zero_of_not_squarefree ns]
  split_ifs with good
  · obtain ⟨hi,hj⟩ := Nat.coprime_mul_iff_right.mp good
    simp [mu,isMultiplicative_moebius.2 hi,isMultiplicative_moebius.2 hj]
    ring
  · rw [mul_zero]
    by_cases hi : g.Coprime i
    · rw [zero j (fun hj => good (Nat.coprime_mul_iff_right.mpr ⟨hi,hj⟩))]
      ring
    · rw [zero i hi]
      ring

theorem common_upper {t i j : ℕ} (hi : 0 < i) (hij : i≤j) :
    0 ≤ commonWeight t i j ∧
    commonWeight t i j ≤ ((t.sqrt:ℝ)/j)*(3+Real.log t) := by
  have jp : 0<j := hi.trans_le hij
  have non : 0≤3+Real.log t := by
    by_cases ht : t=0
    · simp [ht]
    · have := Real.log_nonneg (show (1:ℝ)≤t by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht)
      linarith
  let f := fun g : ℕ => if g.Coprime (i*j) then mu g^2 * defect t ((g*i)*(g*j)) else 0
  have h (g : ℕ) (hg : g∈I (t.sqrt/j)) : 0≤f g ∧ f g ≤ 3+Real.log t := by
    obtain ⟨gp,gb⟩ := mem_Ioc.mp hg
    dsimp [f]
    split_ifs
    · have gj := (Nat.le_div_iff_mul_le jp).mp gb
      have gi := (Nat.mul_le_mul_left g hij).trans gj
      have den := Nat.mul_pos (Nat.mul_pos gp hi) (Nat.mul_pos gp jp)
      have db := defect_bounds den ((Nat.mul_le_mul gi gj).trans (Nat.sqrt_le t))
      have hm : |((μ g : ℤ):ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=g)
      have hm2 : mu g^2≤1 := by
        change ((μ g : ℤ):ℝ)^2≤1
        nlinarith [sq_abs ((μ g:ℤ):ℝ),mul_self_le_mul_self (abs_nonneg _) hm]
      have tp := den.trans_le ((Nat.mul_le_mul gi gj).trans (Nat.sqrt_le t))
      have hd : (1:ℝ) ≤ ↑((g*i)*(g*j)) := by exact_mod_cast den
      have hl := Real.log_le_log (div_pos (Nat.cast_pos.mpr tp) (Nat.cast_pos.mpr den))
        (div_le_self (Nat.cast_nonneg t) hd)
      exact ⟨mul_nonneg (sq_nonneg _) db.1,(mul_le_of_le_one_left db.1 hm2).trans (db.2.trans (by linarith))⟩
    · exact ⟨le_rfl,non⟩
  refine ⟨sum_nonneg (fun g hg => (h g hg).1),(sum_le_sum (fun g hg => (h g hg).2)).trans ?_⟩
  simp only [sum_const,I,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  gcongr
  exact Nat.cast_div_le

/-- A uniform family bound, with at most W reduced numerators selected at each height. -/
theorem sparse_common_upper (t W : ℕ) (F : ℕ → Finset ℕ)
    (size : ∀ j ∈ I t.sqrt, (F j).card ≤ W)
    (valid : ∀ j ∈ I t.sqrt, ∀ i ∈ F j, 0 < i ∧ i≤j) :
    (∑ j ∈ I t.sqrt, ∑ i ∈ F j, commonWeight t i j) ≤
      W * (t.sqrt:ℝ) * (3+Real.log t) * H t.sqrt := by
  have cc : 0≤3+Real.log t := by
    rcases t with _|t
    · norm_num
    · have := Real.log_nonneg (show (1:ℝ)≤(t+1:ℕ) by exact_mod_cast Nat.le_add_left 1 t)
      linarith
  have hh : H t.sqrt = ∑ j ∈ I t.sqrt, (j:ℝ)⁻¹ := rfl
  rw [hh,mul_sum]
  apply sum_le_sum
  intro j hj
  refine (sum_le_sum (fun i hi => (common_upper (t:=t) (valid j hj i hi).1 (valid j hj i hi).2).2)).trans ?_
  simp only [sum_const,nsmul_eq_mul]
  calc _ ≤ (W:ℝ)*((t.sqrt:ℝ)/j*(3+Real.log t)) :=
         mul_le_mul_of_nonneg_right (by exact_mod_cast size j hj) (by positivity)
       _ = _ := by ring

theorem top_multiplier {t p q : ℕ} (hq : q≤t.sqrt) (ht : t.sqrt<2*q) :
    commonWeight t p q = defect t (p*q) := by
  have qp : 0<q := by omega
  have one : t.sqrt/q=1 := by
    have hu := (Nat.div_lt_iff_lt_mul qp).mpr ht
    have hl := Nat.div_pos hq qp
    omega
  simp [commonWeight,one,I,mu]

def upperPrimes (t : ℕ) :=
  (I t.sqrt).filter fun p => p.Prime ∧ t.sqrt < 2*p

/-- Ordered distinct prime pairs in the upper half of the divisor box already
carry at least one quarter of a unit per pair with their actual positive sign. -/
theorem upper_prime_mass (t : ℕ) :
    ((upperPrimes t).card:ℝ) * (((upperPrimes t).card-1:ℕ):ℝ) / 4 ≤
      ∑ q ∈ upperPrimes t, ∑ p ∈ (upperPrimes t).erase q,
        mu p * mu q * commonWeight t p q := by
  let S := upperPrimes t
  change (S.card:ℝ) * ((S.card-1:ℕ):ℝ)/4 ≤ _
  calc _ = ∑ q ∈ S, ∑ _p ∈ S.erase q, (1:ℝ)/4 := by
         symm
         simp only [sum_const,nsmul_eq_mul]
         rw [sum_congr rfl (fun q hq => by rw [card_erase_of_mem hq])]
         simp [div_eq_mul_inv,mul_assoc]
       _ ≤ _ := by
         apply sum_le_sum
         intro q hq
         apply sum_le_sum
         intro p hp
         obtain ⟨hqI,hprimeq,hqt⟩ := mem_filter.mp hq
         obtain ⟨hpI,hprimep,_⟩ := mem_filter.mp (mem_of_mem_erase hp)
         rw [top_multiplier (mem_Ioc.mp hqI).2 hqt]
         simp only [mu,intCoe_apply,moebius_apply_prime hprimep,moebius_apply_prime hprimeq]
         norm_num
         exact (defect_range (Nat.mul_pos hprimep.pos hprimeq.pos)
           ((Nat.mul_le_mul (mem_Ioc.mp hpI).2 (mem_Ioc.mp hqI).2).trans (Nat.sqrt_le t))).1

/-- The full signed remainder inherits an unconditional upper estimate at every cutoff. -/
theorem remainder_upper : ∃ a C L : ℝ, 0<a ∧ 0≤C ∧ 0≤L ∧ ∀ t : ℕ,
    R t ≤ C*t*Real.exp (-a*Real.sqrt (Real.log t)) + L*(t.sqrt:ℝ) := by
  obtain ⟨a,C,ha,hC,hS⟩ := PrimeFirst.signed_decay
  obtain ⟨B,hB,hA⟩ := A_sqrt
  refine ⟨a,C,2*B,ha,hC,by positivity,fun t => ?_⟩
  have eqn := divisor_pair_identity t
  have d := (diagonal_sqrt t).1
  have s := (le_abs_self _).trans (hS t)
  have bound := (neg_le_abs (A t)).trans (hA t)
  linarith

end DivisorPair
