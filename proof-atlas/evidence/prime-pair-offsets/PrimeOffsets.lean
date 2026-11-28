import CommonMultipliers
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius Topology
open private PrimeFirst.shell_limit PrimeFirst.mem_shell from PrimeFirst
open private OuterDensity.mertens_limit from OuterDensity
noncomputable section

namespace PrimeOffsets
open DivisorPair

/-- Positive-sign endpoints in the upper half of the divisor box. -/
def payers (t : ℕ) := PrimeFirst.shell 1 t.sqrt 1
def demand (t p : ℕ) := ∑ q ∈ (upperPrimes t).erase p, defect t (p*q)
def credit (t p : ℕ) := ∑ n ∈ payers t, defect t (p*n)
def unpaid (t : ℕ) := ∑ p ∈ upperPrimes t, max 0 (demand t p-credit t p)

private theorem top_defect {t p n : ℕ} (hp : p ∈ upperPrimes t)
    (hn : n≤t.sqrt) (hn' : t.sqrt<2*n) : 1/4 ≤ defect t (p*n) ∧ defect t (p*n) ≤ 7 := by
  obtain ⟨hpI,hprime,hpt⟩ := mem_filter.mp hp
  have np : 0<n := by omega
  have pp := hprime.pos
  have pn := Nat.mul_pos pp np
  have leT := (Nat.mul_le_mul (mem_Ioc.mp hpI).2 hn).trans (Nat.sqrt_le t)
  have h4 : t ≤ 4*(p*n) := by
    have h := Nat.mul_le_mul (show t.sqrt+1 ≤ 2*p by omega) (show t.sqrt+1≤2*n by omega)
    exact (Nat.lt_succ_sqrt t).le.trans (h.trans_eq (by ring))
  have v : (t:ℝ)/(p*n:ℕ) ≤ 4 := (div_le_iff₀ (Nat.cast_pos.mpr pn)).mpr (by exact_mod_cast h4)
  have logb := Real.log_le_self (show 0≤(t:ℝ)/(p*n:ℕ) by positivity)
  have h := defect_range pn leT
  exact ⟨h.1,by linarith [h.2]⟩

theorem payer_sign {t p n : ℕ} (hp : p∈upperPrimes t) (hn : n∈payers t) :
    p.Coprime n ∧ mu p * mu n = -1 ∧ n ∉ upperPrimes t := by
  obtain ⟨hpi,pp,hp2⟩ := mem_filter.mp hp
  obtain ⟨hlo,hhi,_,hmu⟩ := (PrimeFirst.mem_shell ..).mp hn
  have np : ¬n.Prime := by
    intro h
    rw [moebius_apply_prime h] at hmu
    norm_num at hmu
  refine ⟨pp.coprime_iff_not_dvd.mpr ?_,?_,fun h => np (mem_filter.mp h).2.1⟩
  · rintro ⟨k,hk⟩
    have pp0 := pp.pos
    have hk2 : k<2 := by
      by_contra! hh
      have h := Nat.mul_le_mul_left p hh
      omega
    interval_cases k <;> simp_all
  · simp [mu,moebius_apply_prime pp,hmu]

private lemma demand_le {t p : ℕ} (hp : p∈upperPrimes t) :
    demand t p ≤ 7*((upperPrimes t).card:ℝ) := by
  unfold demand
  calc _ ≤ ∑ _q ∈ (upperPrimes t).erase p, (7:ℝ) := by
          apply sum_le_sum
          intro q hq
          obtain ⟨hI,_,hu⟩ := mem_filter.mp (mem_of_mem_erase hq)
          exact (top_defect hp (mem_Ioc.mp hI).2 hu).2
       _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          rw [mul_comm (7:ℝ)]
          gcongr
          exact erase_subset p (upperPrimes t)

private lemma credit_ge {t p : ℕ} (hp : p∈upperPrimes t) :
    ((payers t).card:ℝ)/4 ≤ credit t p := by
  unfold credit
  calc _ = ∑ _n ∈ payers t, (1:ℝ)/4 := by simp [div_eq_mul_inv]
       _ ≤ _ := by
         apply sum_le_sum
         intro n hn
         obtain ⟨hl,hu,_,_⟩ := (PrimeFirst.mem_shell ..).mp hn
         exact (top_defect hp hu (by omega)).1

/-- Splitting a fractional payment within a row preserves both the sign difference
and the unused negative credit. Charge each ordered pair only within its first-coordinate row. -/
theorem row_budget (d c : ℝ) (hd : 0≤d) (hc : 0≤c) :
    let paid := min d c
    0 ≤ paid ∧ paid ≤ d ∧ paid ≤ c ∧
    d-paid=max 0 (d-c) ∧ (d-paid)-(c-paid)=d-c := by
  dsimp
  exact ⟨le_min hd hc,min_le_left ..,min_le_right ..,by cases le_total d c <;> simp_all,by ring⟩

/-- When a negative row has capacity c, these fractions spend exactly d. -/
theorem fractional_payment {ι : Type*} (s : Finset ι) (w : ι → ℝ) (d : ℝ)
    (hw : ∀ i ∈ s, 0≤w i) (hd : 0≤d) (fits : d ≤ ∑ i ∈ s, w i) :
    ∃ f : ι → ℝ, (∀ i ∈ s, 0≤f i ∧ f i≤w i) ∧ ∑ i ∈ s, f i=d := by
  let c := ∑ i ∈ s, w i
  by_cases h : c=0
  · have : d=0 := le_antisymm (fits.trans_eq h) hd
    exact ⟨fun _ => 0,fun i hi => ⟨le_rfl,hw i hi⟩,by simp [this]⟩
  have cp : 0<c := lt_of_le_of_ne (sum_nonneg hw) (Ne.symm h)
  refine ⟨fun i => (d/c)*w i,fun i hi => ⟨mul_nonneg (div_nonneg hd cp.le) (hw i hi),
    mul_le_of_le_one_left (hw i hi) ((div_le_one cp).mpr fits)⟩,?_⟩
  rw [← mul_sum]
  change d/c*c=d
  field_simp

private lemma plenty : ∀ᶠ B : ℕ in atTop,
    28*(B.primesLE.card:ℝ) ≤ ((PrimeFirst.shell 1 B 1).card:ℝ) := by
  have hM : Tendsto (fun t : ℕ => PrimeFirst.M 1 t/t) atTop (𝓝 0) := by
    have e : PrimeFirst.coeff 1 = fun n => (μ n:ℝ) := by funext n; simp [PrimeFirst.coeff]
    simpa only [PrimeFirst.M,e] using OuterDensity.mertens_limit
  let d := AtlasPairs.density 1 / 8
  have hd : 0<d := by simp [d,AtlasPairs.density]; positivity
  have hs := (tendsto_order.mp (PrimeFirst.shell_limit 1 (by decide) 1 (Or.inl rfl) hM)).1 d (by dsimp [d] at hd ⊢;linarith)
  have cp := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  have loglim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hs,cp,loglim.eventually_ge_atTop (28*(Real.log 4+1)/d),eventually_ge_atTop 2] with B hb hpi hlog hB
  have bp : 0<(B:ℝ) := by exact_mod_cast (show 0<B by omega)
  have lg : 0<Real.log (B:ℝ) := Real.log_pos (by exact_mod_cast (show 1<B by omega))
  simp only [Nat.floor_natCast] at hpi
  change 28*(Real.log 4+1)/d ≤ Real.log (B:ℝ) at hlog
  have r := (div_le_iff₀ hd).mp hlog
  rw [Nat.primesLE_card_eq_primeCounting]
  have h1 := (le_div_iff₀ lg).mp hpi
  have h2 := (lt_div_iff₀ bp).mp hb
  apply le_of_not_gt
  intro bad
  nlinarith [mul_lt_mul_of_pos_right bad lg,mul_le_mul_of_nonneg_right r bp.le,mul_lt_mul_of_pos_right h2 lg]

theorem eventually_row_covered : ∀ᶠ t : ℕ in atTop,
    ∀ p ∈ upperPrimes t, demand t p ≤ credit t p := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp plenty
  apply eventually_atTop.mpr
  refine ⟨k*k,fun t ht p hp => ?_⟩
  have small : upperPrimes t ⊆ t.sqrt.primesLE := by
    intro q hq
    obtain ⟨hI,hp',_⟩ := mem_filter.mp hq
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hI).2,hp'⟩
  have card : ((upperPrimes t).card:ℝ) ≤ (t.sqrt.primesLE.card:ℝ) := by exact_mod_cast card_le_card small
  have h := hk t.sqrt (Nat.le_sqrt.mpr ht)
  have h' := credit_ge hp
  change ((PrimeFirst.shell 1 t.sqrt 1).card:ℝ)/4 ≤ _ at h'
  linarith [demand_le hp]

theorem eventually_unpaid_zero : ∀ᶠ t : ℕ in atTop, unpaid t=0 := by
  filter_upwards [eventually_row_covered] with t ht
  exact sum_eq_zero (fun p hp => max_eq_left (sub_nonpos.mpr (ht p hp)))

/-- A single constant covers the finite initial range also. -/
theorem unpaid_sqrt : ∃ C : ℝ, 0≤C ∧ ∀ t : ℕ, unpaid t≤C*(t.sqrt:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_unpaid_zero
  let C := ∑ i ∈ range N, unpaid i
  have non (i : ℕ) : 0≤unpaid i := sum_nonneg (fun _ _ => le_max_left ..)
  have hc : 0≤C := sum_nonneg (fun i _ => non i)
  refine ⟨C,hc,fun t => ?_⟩
  by_cases large : N≤t
  · rw [hN t large]; positivity
  by_cases hz : t=0
  · simp [hz,unpaid,upperPrimes,I]
  have inC := single_le_sum (f:=unpaid) (fun i _ => non i) (mem_range.mpr (lt_of_not_ge large))
  exact inC.trans (le_mul_of_one_le_right hc (by exact_mod_cast (Nat.le_sqrt.mpr (by simpa using (Nat.one_le_iff_ne_zero.mpr hz)) : 1≤t.sqrt)))

private def entry (t p n : ℕ) : ℝ :=
  if p=n then 0 else mu p * mu n * defect t (p*n)

/-- Sum on the complement of the two sets of ordered pairs used by the prime rows. -/
def outside (t : ℕ) (allowed : Finset ℕ) : ℝ := ∑ p ∈ I t.sqrt, ∑ n ∈ I t.sqrt,
  if p∈upperPrimes t ∧ (n∈upperPrimes t ∨ n∈allowed) then 0 else entry t p n

private lemma masked {α : Type*} [DecidableEq α] (s u : Finset α)
    (inc : u⊆s) (f : α → ℝ) :
    (∑ n ∈ s, if n∈u then f n else 0) = ∑ n ∈ u, f n := by
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter]
  exact ⟨And.right, fun h => ⟨inc h,h⟩⟩

private lemma split_row (t p : ℕ) (allowed : Finset ℕ) (sub : allowed ⊆ payers t) :
    (∑ n ∈ I t.sqrt, entry t p n) =
      (∑ n ∈ I t.sqrt, if p∈upperPrimes t ∧ (n∈upperPrimes t ∨ n∈allowed) then 0 else entry t p n) +
      (if p∈upperPrimes t then demand t p-(∑ n ∈ allowed, defect t (p*n)) else 0) := by
  by_cases h : p∈upperPrimes t
  · have pi : upperPrimes t ⊆ I t.sqrt := filter_subset _ _
    have ci : allowed ⊆ I t.sqrt := by
      intro n hn
      obtain ⟨hl,hu,_,_⟩ := (PrimeFirst.mem_shell ..).mp (sub hn)
      exact mem_Ioc.mpr ⟨by omega,hu⟩
    simp only [h,ite_true,true_and]
    unfold demand
    rw [← masked _ _ ((erase_subset p _).trans pi),← masked _ _ ci,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hn : n∈allowed
    · obtain ⟨_,sign,no⟩ := payer_sign h (sub hn)
      have ne : p≠n := fun hh => no (hh ▸ h)
      change (↑(μ p):ℝ)*↑(μ n) = -1 at sign
      simp [hn,no,ne,entry,sign]
    · by_cases pr : n∈upperPrimes t
      · by_cases eq : p=n
        · subst n
          simp [entry,h,hn]
        · have p1 := (mem_filter.mp h).2.1
          have p2 := (mem_filter.mp pr).2.1
          simp [entry,hn,pr,eq,Ne.symm eq,mu,moebius_apply_prime p1,moebius_apply_prime p2]
      · simp [hn,pr]
  · simp [h]

theorem full_remainder_split (t : ℕ) (allowed : Finset ℕ) (sub : allowed ⊆ payers t) : R t =
    outside t allowed + (∑ p ∈ upperPrimes t, (demand t p-∑ n ∈ allowed, defect t (p*n))) -
    z2*t*(V t.sqrt)^2 := by
  unfold R off outside
  congr 1
  change (∑ p ∈ I t.sqrt, ∑ n ∈ I t.sqrt, entry t p n) = _
  rw [← masked (I t.sqrt) (upperPrimes t) (filter_subset _ _),← sum_add_distrib]
  exact sum_congr rfl (fun p _ => split_row t p allowed sub)

/-- A signed comparison remains on the complementary pairs even after prime coverage. -/
theorem eventually_complement_upper : ∀ᶠ t : ℕ in atTop,
    R t ≤ outside t (payers t)-z2*t*(V t.sqrt)^2 := by
  filter_upwards [eventually_row_covered] with t ht
  rw [full_remainder_split t (payers t) (Subset.rfl)]
  have hs := sum_nonpos (s:=upperPrimes t) (f:=fun p => demand t p-credit t p)
    (fun p hp => sub_nonpos.mpr (ht p hp))
  unfold credit at hs
  linarith

/-- The three disjoint semiprime buckets, each indexed by its least prime factor. -/
def semiprimes235 (t : ℕ) := (payers t).filter fun n =>
  (n.minFac=2 ∨ n.minFac=3 ∨ n.minFac=5) ∧ (n/n.minFac).Prime

theorem three_bucket_balance (t : ℕ) :
    let pool := semiprimes235 t
    let slack := fun p => (∑ n ∈ pool, defect t (p*n))-demand t p
    R t = outside t pool + (∑ p ∈ upperPrimes t, max 0 (-slack p)) -
      (∑ p ∈ upperPrimes t, max 0 (slack p)) - z2*t*(V t.sqrt)^2 := by
  dsimp only
  rw [full_remainder_split t (semiprimes235 t) (filter_subset _ _)]
  congr 1
  rw [add_sub_assoc,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  cases le_total (demand t p) (∑ n ∈ semiprimes235 t, defect t (p*n)) <;> grind

theorem eventual_payment : ∀ᶠ t : ℕ in atTop, ∀ p ∈ upperPrimes t,
    ∃ f : ℕ → ℝ, (∀ n ∈ payers t, 0≤f n ∧ f n≤defect t (p*n)) ∧
      ∑ n ∈ payers t, f n=demand t p := by
  filter_upwards [eventually_row_covered] with t ht
  intro p hp
  apply fractional_payment _ _ _ _ _ (ht p hp)
  · intro n hn
    obtain ⟨lo,hi,_,_⟩ := (PrimeFirst.mem_shell ..).mp hn
    exact (by norm_num : (0:ℝ)≤1/4).trans (top_defect hp hi (by omega)).1
  · apply sum_nonneg
    intro q hq
    obtain ⟨hi,_,htop⟩ := mem_filter.mp (mem_of_mem_erase hq)
    exact (by norm_num : (0:ℝ)≤1/4).trans (top_defect hp (mem_Ioc.mp hi).2 htop).1

theorem full_absolute_bound : ∃ a C L : ℝ, 0<a ∧ 0≤C ∧ 0≤L ∧ ∀ t : ℕ,
    |R t| ≤ C*t*Real.exp (-a*Real.sqrt (Real.log t)) + L*(t.sqrt:ℝ) := by
  obtain ⟨a,C,ha,hC,hs⟩ := PrimeFirst.signed_decay
  obtain ⟨b,hb,hA⟩ := A_sqrt
  refine ⟨a,C,2*b+9,ha,hC,by positivity,fun t => ?_⟩
  have hrow := divisor_pair_identity t
  have ha' := abs_le.mp (hA t)
  have hs' := abs_le.mp (hs t)
  have hdiag := diagonal_sqrt t
  apply abs_le.mpr
  constructor <;> linarith

end PrimeOffsets
