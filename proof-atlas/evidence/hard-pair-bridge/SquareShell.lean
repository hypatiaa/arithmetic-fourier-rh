import QuadraticBridge
import Downstream
open Finset ArithmeticFunction
noncomputable section
namespace HardPair.SquareShell
open DivisorPair QuadraticBridge

private abbrev b : AF := mu * recip

private lemma b_mult : IsMultiplicative b := by
  apply isMultiplicative_moebius.intCast.mul
  constructor
  · simp [recip]
  · intro x y _
    simp [recip,mul_comm]

private lemma prefix_divisors (n : ℕ) : (∑ d ∈ n.divisors, b d) = (n:ℝ)⁻¹ := by
  have e : b * Z = recip := by
    change mu*recip*Z=recip
    rw [mul_right_comm, show mu*Z=1 from coe_moebius_mul_coe_zeta,one_mul]
  have h := DFunLike.congr_fun e n
  change (b * (↑zeta : AF)) n = (n:ℝ)⁻¹ at h
  rwa [coe_mul_zeta_apply] at h

/-- Every increment of the signed row has magnitude at most one. -/
theorem abs_coefficient_le_one (n : ℕ) : |(mu*recip) n|≤1 := by
  change |b n| ≤ 1
  apply Nat.recOnPrimeCoprime (motive:=fun n => |b n|≤1) _ _ _ n
  · simp
  · intro p k hp
    cases k with
    | zero => rw [pow_zero,b_mult.1]; norm_num
    | succ j =>
      have a := prefix_divisors (p^j)
      have c := prefix_divisors (p^(j+1))
      rw [Nat.sum_divisors_prime_pow hp] at a c
      rw [sum_range_succ] at c
      rw [a] at c
      have unit (i : ℕ) : 0≤((p^i:ℕ):ℝ)⁻¹ ∧ ((p^i:ℕ):ℝ)⁻¹≤1 := by
        constructor
        · positivity
        · apply inv_le_one_of_one_le₀
          exact_mod_cast Nat.one_le_pow _ _ hp.pos
      obtain ⟨h1,h2⟩ := unit j
      obtain ⟨h3,h4⟩ := unit (j+1)
      apply abs_le.mpr
      constructor <;> linarith
  · intro x y _ _ cop hx hy
    rw [b_mult.2 cop,abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem row_between {a b' : ℕ} (h : a≤b') :
    |(OuterMatching.signedRow b':ℝ) - (OuterMatching.signedRow a:ℝ)| ≤ (b'-a:ℕ) := by
  rw [row_eq,row_eq]
  have hsum := sum_Ioc_consecutive (fun n => (mu*recip) n) (Nat.zero_le a) h
  change |(∑ i ∈ I b', (mu*recip) i) - ∑ i ∈ I a,(mu*recip) i| ≤ _
  rw [show (∑ i ∈ I b', (mu*recip) i) - ∑ i ∈ I a,(mu*recip) i =
      ∑ i ∈ Ioc a b', (mu*recip) i by unfold I; linarith]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => abs_coefficient_le_one i)).trans_eq (by simp))

private lemma shell_width {t u B : ℕ} (ht : t.sqrt=B) (hu : u.sqrt=B) :
    |(OuterMatching.signedRow t:ℝ)-(OuterMatching.signedRow u:ℝ)| ≤ 2*(B:ℝ) := by
  have t0 := Nat.sqrt_le t
  have t1 := Nat.lt_succ_sqrt t
  have u0 := Nat.sqrt_le u
  have u1 := Nat.lt_succ_sqrt u
  rw [ht] at t0 t1
  rw [hu] at u0 u1
  have size {x y : ℕ} (hx : x < (B+1)*(B+1)) (hy : B*B≤y) : x-y≤2*B := by
    have e : (B+1)*(B+1) = B*B + 2*B + 1 := by ring
    omega
  rcases le_total u t with h|h
  · exact (row_between h).trans (by exact_mod_cast size t1 u0)
  · rw [abs_sub_comm]
    exact (row_between h).trans (by exact_mod_cast size u1 t0)

def shellLower : Prop := ∃ C : ℝ, 0≤C ∧ ∀ B : ℕ, ∃ u : ℕ,
  u.sqrt=B ∧ -(C*(B:ℝ)) ≤ Q u

/-- Just one good quadratic value anywhere in each square shell suffices. -/
theorem one_sample_per_shell : shellLower ↔ FiveCredit.upperSqrt R := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨a,ha,hA⟩ := A_sqrt
    refine ⟨c+4*a+2,by positivity,fun t => ?_⟩
    obtain ⟨u,hu,hq⟩ := h t.sqrt
    have d := (diagonal_sqrt t).1
    have step := (abs_le.mp (shell_width (t:=t) rfl hu)).2
    have tr := divisor_pair_identity t
    have ur := divisor_pair_identity u
    rw [full_signed_identity u] at ur
    have al := (abs_le.mp (hA t)).1
    have au := (abs_le.mp (hA u)).2
    rw [hu] at au
    nlinarith
  · intro h
    obtain ⟨c,hc,hq⟩ := lower_quadratic_iff.mp h
    refine ⟨c,hc,fun B => ⟨B*B,Nat.sqrt_eq B,?_⟩⟩
    have h := hq (B*B)
    rw [Nat.sqrt_eq] at h
    linarith

/-- The lower bound need only hold on average over cutoffs with the same divisor box. -/
def shellAverage : Prop := ∃ C : ℝ, 0≤C ∧ ∀ B : ℕ,
  -(C*(B:ℝ))*((2*B+1:ℕ):ℝ) ≤ ∑ h ∈ range (2*B+1), Q (B*B+h)

private lemma in_shell (B h : ℕ) (hh : h∈range (2*B+1)) : (B*B+h).sqrt=B := by
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    have a := mem_range.mp hh
    nlinarith
  · exact Nat.le_sqrt.mpr (by omega)

theorem averaged_lower_iff_upper : shellAverage ↔ FiveCredit.upperSqrt R := by
  constructor
  · rintro ⟨c,hc,hs⟩
    apply one_sample_per_shell.mp
    refine ⟨c,hc,fun B => ?_⟩
    obtain ⟨i,hi,hm⟩ := exists_max_image (range (2*B+1)) (fun h => Q (B*B+h))
      (nonempty_range_iff.mpr (by omega))
    refine ⟨B*B+i,in_shell B i hi,?_⟩
    have s := sum_le_sum hm
    have ub : (∑ h ∈ range (2*B+1), Q (B*B+h)) ≤ ((2*B+1:ℕ):ℝ)*Q (B*B+i) := by
      simpa only [sum_const,card_range,nsmul_eq_mul] using s
    have pos : (0:ℝ)<((2*B+1:ℕ):ℝ) := by positivity
    apply le_of_mul_le_mul_right (a:=((2*B+1:ℕ):ℝ)) _ pos
    simpa only [mul_comm (Q (B*B+i)) _] using (hs B).trans ub
  · intro h
    obtain ⟨c,hc,hq⟩ := lower_quadratic_iff.mp h
    refine ⟨c,hc,fun B => ?_⟩
    have s : ∀ j∈range (2*B+1), -(c*(B:ℝ))≤Q (B*B+j) := by
      intro j hj
      have b := hq (B*B+j)
      rw [in_shell B j hj] at b
      linarith
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm (-(c*(B:ℝ))) _] using sum_le_sum s

theorem rh_of_shell_average (h : shellAverage) : RiemannHypothesis := by
  obtain ⟨c,hc,hR⟩ := averaged_lower_iff_upper.mp h
  apply HardPair.Downstream.riemannHypothesis_of_upper_sqrt
  refine ⟨c,hc,Filter.Eventually.of_forall (fun t => (hR t).trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ hc
  have hs : (t.sqrt : ℝ)*(t.sqrt : ℝ) ≤ (t:ℝ) := by exact_mod_cast Nat.sqrt_le t
  have hr := Real.sqrt_le_sqrt hs
  rwa [← sq,Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_eq_rpow] at hr

end HardPair.SquareShell
