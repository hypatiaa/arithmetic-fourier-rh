import QuadraticBridge
open Finset ArithmeticFunction
open private PrimeOffsets.masked from PrimeOffsets
noncomputable section
namespace BandPayment
open DivisorPair QuadraticBridge

def innerBox (m : ℕ) := I (38*m)
def incidence (m a : ℕ) := #((rightBand m).filter (fun n => a ∣ n))

private lemma proper_divisors {m n : ℕ} (_hm : 0 < m) (hn : n ∈ rightBand m) :
    (innerBox m).filter (fun a => a ∣ n) = n.divisors.erase n := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  ext a
  simp only [innerBox,I,mem_filter,mem_Ioc,mem_erase,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨ha,hsmall⟩,dv⟩
    exact ⟨by omega,dv,by omega⟩
  · rintro ⟨ne,dv,hpos⟩
    have positive : 0 < a := Nat.pos_of_dvd_of_pos dv (by omega)
    obtain ⟨k,hk⟩ := dv
    have k2 : 2≤k := by
      by_contra! hh
      interval_cases k <;> simp_all
    have lower := Nat.mul_le_mul_left a k2
    exact ⟨⟨positive,by omega⟩,⟨k,hk⟩⟩

private lemma divisor_cancel {m n : ℕ} (hm : 0 < m) (hn : n∈rightBand m) :
    (∑ a ∈ innerBox m, if a∣n then mu a else 0) = -mu n := by
  rw [← sum_filter,proper_divisors hm hn]
  have low := (mem_Ioc.mp hn).1
  have hpos : n≠0 := by omega
  have hne : n≠1 := by omega
  have full : (∑ a ∈ n.divisors, mu a)=0 := by
    rw [← coe_mul_zeta_apply]
    change (mu*Z) n=0
    rw [show mu*Z=1 from coe_moebius_mul_coe_zeta]
    simp [hne]
  have e := sum_erase_add n.divisors mu (Nat.mem_divisors.mpr ⟨dvd_refl n,hpos⟩)
  linarith

/-- The imbalance on the whole right band equals minus its proper-divisor incidence sum. -/
theorem transfer (m : ℕ) (hm : 0 < m) :
    (∑ a ∈ innerBox m, mu a * (incidence m a:ℝ)) =
      -(∑ n ∈ rightBand m, mu n) := by
  have col (a : ℕ) : mu a*(incidence m a:ℝ) =
      ∑ n ∈ rightBand m, if a∣n then mu a else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,incidence,mul_comm]
  simp_rw [col]
  rw [sum_comm,← sum_neg_distrib]
  exact sum_congr rfl (fun n hn => divisor_cancel hm hn)

private lemma incidence_le {m a : ℕ} (ha : a∈innerBox m) :
    a*incidence m a ≤ 39*m := by
  obtain ⟨ap,au⟩ := mem_Ioc.mp ha
  have ct : incidence m a ≤ #(Ioc (75*m/a) (76*m/a)) := by
    apply card_le_card_of_injOn (fun n => n/a)
    · intro n hn
      obtain ⟨hr,dv⟩ := mem_filter.mp hn
      obtain ⟨nl,nu⟩ := mem_Ioc.mp hr
      have eq := Nat.div_mul_cancel dv
      exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ap).mpr (by simpa [eq] using nl),
        Nat.div_le_div_right nu⟩
    · intro n hn k hk e
      have d := (mem_filter.mp hn).2
      have d' := (mem_filter.mp hk).2
      change n/a=k/a at e
      simpa only [Nat.div_mul_cancel d,Nat.div_mul_cancel d'] using congrArg (fun j => j*a) e
  rw [Nat.card_Ioc] at ct
  have v := Nat.mul_le_mul_left a ct
  rw [Nat.mul_sub, Nat.mul_comm a (76*m/a),Nat.mul_comm a (75*m/a)] at v
  have l := Nat.div_mul_le_self (76*m) a
  have r := Nat.mod_add_div (75*m) a
  have bound := Nat.mod_lt (75*m) ap
  rw [Nat.mul_comm a (75*m/a)] at r
  omega

private lemma nat_le_K (q : ℕ) : (q:ℝ) ≤ K q := by
  rcases q with _|q
  · simp [K,pref,I]
  rw [K_eq]
  have h1 : 1∈I (q+1) := mem_Ioc.mpr ⟨by decide,by omega⟩
  have h := single_le_sum (f:=fun k => (((q+1)/k:ℕ):ℝ)/(k:ℝ))
    (fun i (_ : i∈I (q+1)) => by positivity) h1
  simpa using h

/-- Fraction of an ordered inner coefficient reserved for the payment. -/
def debit (m a b : ℕ) : ℝ := 3/2*(incidence m a:ℝ)*(incidence m b:ℝ)

theorem quarter_capacity {t m a b : ℕ} (ht : 10000*(m*m)≤t)
    (ha : a∈innerBox m) (hb : b∈innerBox m) :
    0≤debit m a b ∧ 4*debit m a b ≤ K (t/(a*b)) := by
  have ap := (mem_Ioc.mp ha).1
  have bp := (mem_Ioc.mp hb).1
  have mul := Nat.mul_le_mul (incidence_le ha) (incidence_le hb)
  have fit : (6*(incidence m a*incidence m b))*(a*b) ≤ t := by
    have z := Nat.mul_le_mul_left 6 mul
    nlinarith
  have cnt := (Nat.le_div_iff_mul_le (Nat.mul_pos ap bp)).mpr fit
  have cast : (6:ℝ)*((incidence m a:ℝ)*(incidence m b:ℝ)) ≤ ((t/(a*b):ℕ):ℝ) := by
    exact_mod_cast cnt
  unfold debit
  exact ⟨by positivity,by linarith [cast.trans (nat_le_K (t/(a*b)))]⟩

def payment (m : ℕ) : ℝ := ∑ a ∈ innerBox m, ∑ b ∈ innerBox m,
  mu a * mu b * debit m a b

theorem payment_eq (m : ℕ) (hm : 0 < m) :
    payment m = 3/2*(∑ n ∈ rightBand m, mu n)^2 := by
  rw [← neg_sq (∑ n ∈ rightBand m, mu n),← transfer m hm]
  unfold payment debit
  simp only [sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem paid_band {m t : ℕ} (hm : 0 < m) (ht : 10000*(m*m)≤t) (ht' : t≤11000*(m*m)) :
    bandForm t m mu + payment m =
    5/2*((∑ a ∈ leftBand m,mu a)+(∑ b ∈ rightBand m,mu b))^2 := by
  rw [two_band_identity hm ht ht',payment_eq m hm]
  ring

end BandPayment
