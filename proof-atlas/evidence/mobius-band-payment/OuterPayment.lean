import BandPayment
open Finset ArithmeticFunction
open private BandPayment.nat_le_K from BandPayment
open private PrimeOffsets.masked from PrimeOffsets
noncomputable section
namespace OuterPayment
open DivisorPair QuadraticBridge

def outer (B : ℕ) := Ioc (B/2) B
def inner (B : ℕ) := I (B/2)
def low (t B n : ℕ) : Prop := 3*n*(B/2+1)≤t
instance (t B n : ℕ) : Decidable (low t B n) := by unfold low; infer_instance
def target (t B n m : ℕ) : ℝ := 5/2 + if low t B n ∧ low t B m then 4/3 else 0
def missing (t B n m : ℕ) := target t B n m - K (t/(n*m))

private lemma K_three : K 3=23/6 := by
  rw [K_eq,show I 3={1,2,3} by decide]
  norm_num

private lemma top_gates {t B n m : ℕ} (hB : t.sqrt=B) (hn : n∈outer B) (hm : m∈outer B) :
    0 ≤ missing t B n m ∧ missing t B n m ≤ 3/2 := by
  obtain ⟨nl,nu⟩ := mem_Ioc.mp hn
  obtain ⟨ml,mu'⟩ := mem_Ioc.mp hm
  have t0 := Nat.sqrt_le t
  have t1 := Nat.lt_succ_sqrt t
  rw [hB] at t0 t1
  let s := B/2+1
  have sp : 0 < s := by dsimp [s]; omega
  have t4 : t < 4*s*s := by
    have sz : B+1 ≤ 2*s := by dsimp [s]; omega
    exact t1.trans_le ((Nat.mul_le_mul sz sz).trans_eq (by ring))
  have ns : s≤n := nl
  have ms : s≤ m := ml
  have np := sp.trans_le ns
  have mp := sp.trans_le ms
  have pos := Nat.mul_pos np mp
  have one : 1≤t/(n*m) := (Nat.le_div_iff_mul_le pos).mpr
    (by simpa using (Nat.mul_le_mul nu mu').trans t0)
  have four : t/(n*m)<4 := (Nat.div_lt_iff_lt_mul pos).mpr
    (by nlinarith [Nat.mul_le_mul ns ms])
  have small {x : ℕ} (hx : low t B x) : 2*x≤3*s := by
    change 3*x*s≤t at hx
    have cmp : 3*x < 4*s := Nat.lt_of_mul_lt_mul_right (hx.trans_lt t4)
    omega
  have both (h : 3≤t/(n*m)) : low t B n ∧ low t B m := by
    have c := (Nat.le_div_iff_mul_le pos).mp h
    constructor
    · change 3*n*s ≤ t
      nlinarith [Nat.mul_le_mul_left (3*n) ms]
    · change 3*m*s ≤ t
      nlinarith [Nat.mul_le_mul_left (3*m) ns]
  have middle (h : low t B n ∧ low t B m) : 2≤t/(n*m) := by
    have g := h.2
    change 3*m*s≤t at g
    apply (Nat.le_div_iff_mul_le pos).mpr
    nlinarith [Nat.mul_le_mul_right m (small h.1)]
  have k1 : K 1=1 := by rw [K_eq,show I 1={1} by decide]; norm_num
  have k2 : K 2=5/2 := by rw [K_eq,show I 2={1,2} by decide]; norm_num
  unfold missing target
  by_cases h : low t B n ∧ low t B m
  · have d := middle h
    rcases (show t/(n*m)=2 ∨ t/(n*m)=3 by omega) with e|e <;> norm_num [h,e,k1,k2,K_three]
  · have d : ¬3≤t/(n*m) := fun hh => h (both hh)
    rcases (show t/(n*m)=1 ∨ t/(n*m)=2 by omega) with e|e <;> norm_num [h,e,k1,k2,K_three]

def multiples (B a : ℕ) := (outer B).filter (fun n => a∣n)

private lemma count {B a : ℕ} (ha : a∈inner B) :
    3*a*(multiples B a).card ≤ 2*B := by
  obtain ⟨ap,au⟩ := mem_Ioc.mp ha
  have c : #(multiples B a) ≤ #(Ioc ((B/2)/a) (B/a)) := by
    apply card_le_card_of_injOn (fun n => n/a)
    · intro n hn
      obtain ⟨hr,dv⟩ := mem_filter.mp hn
      obtain ⟨nl,nu⟩ := mem_Ioc.mp hr
      exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ap).mpr (by simpa only [Nat.div_mul_cancel dv] using nl),
        Nat.div_le_div_right nu⟩
    · intro n hn k hk e
      have d := (mem_filter.mp hn).2
      have d' := (mem_filter.mp hk).2
      change n/a=k/a at e
      simpa only [Nat.div_mul_cancel d,Nat.div_mul_cancel d'] using congrArg (fun j => j*a) e
  rw [Nat.card_Ioc,Nat.div_div_eq_div_mul, Nat.mul_comm 2 a,← Nat.div_div_eq_div_mul] at c
  have ge : 2≤B/a := (Nat.le_div_iff_mul_le ap).mpr (by omega)
  have ct : 3*(multiples B a).card ≤ 2*(B/a) := by omega
  have l := Nat.mul_le_mul_right a ct
  nlinarith [Nat.div_mul_le_self B a]

/-- Reassign each missing outer coefficient by the two proper-divisor incidences. -/
def charge (t B a b : ℕ) : ℝ :=
  ∑ n ∈ multiples B a, ∑ m ∈ multiples B b, missing t B n m

theorem entry_budget {t B a b : ℕ} (hB : t.sqrt=B) (ha : a∈inner B) (hb : b∈inner B) :
    0≤charge t B a b ∧ 4*charge t B a b≤3*K (t/(a*b)) := by
  have cap : charge t B a b ≤ (multiples B a).card*((multiples B b).card*(3/2:ℝ)) := by
    unfold charge
    convert sum_le_sum (s:=multiples B a) (fun n hn => sum_le_sum (s:=multiples B b)
      (fun m hm => (top_gates hB (mem_filter.mp hn).1 (mem_filter.mp hm).1).2)) using 1
    simp
  have size := Nat.mul_le_mul (count ha) (count hb)
  have t0 := Nat.sqrt_le t
  rw [hB] at t0
  have enough : (2*((multiples B a).card*(multiples B b).card))*(a*b)≤t := by nlinarith
  have fit := (Nat.le_div_iff_mul_le (Nat.mul_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1)).mpr enough
  have fit' : (2:ℝ)*((multiples B a).card*(multiples B b).card:ℝ) ≤ ((t/(a*b):ℕ):ℝ) := by exact_mod_cast fit
  constructor
  · apply sum_nonneg
    intro n hn
    exact sum_nonneg (fun m hm => (top_gates hB (mem_filter.mp hn).1 (mem_filter.mp hm).1).1)
  · nlinarith [fit'.trans (BandPayment.nat_le_K (t/(a*b)))]

private lemma local_cancel {B n : ℕ} (hB : 2≤B) (hn : n∈outer B) :
    (∑ a ∈ inner B, if a∣n then mu a else 0) = -mu n := by
  obtain ⟨nl,nu⟩ := mem_Ioc.mp hn
  have eq : (inner B).filter (fun a => a∣n) = n.divisors.erase n := by
    ext a
    simp only [inner,I,mem_filter,mem_Ioc,mem_erase,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_,_⟩,dv⟩
      exact ⟨by omega,dv,by omega⟩
    · rintro ⟨ne,dv,np⟩
      have ap := Nat.pos_of_dvd_of_pos dv (by omega)
      obtain ⟨k,e⟩ := dv
      have k2 : 2≤k := by
        by_contra! hh
        interval_cases k <;> simp_all
      have d := Nat.mul_le_mul_left a k2
      exact ⟨⟨ap,by omega⟩,⟨k,e⟩⟩
  rw [← sum_filter,eq]
  have full : (∑ a ∈ n.divisors,mu a)=0 := by
    rw [← coe_mul_zeta_apply]
    change (mu*Z) n=0
    rw [show mu*Z=1 from coe_moebius_mul_coe_zeta]
    simp [show n≠1 by omega]
  have e := sum_erase_add n.divisors mu (Nat.mem_divisors.mpr ⟨dvd_refl n,by omega⟩)
  linarith

/-- A single transfer preserves all signed incidences, including collisions. -/
theorem linear_transfer {B : ℕ} (hB : 2≤B) (f : ℕ → ℝ) :
    (∑ a ∈ inner B, mu a * ∑ n ∈ multiples B a, f n) =
      -(∑ n ∈ outer B, mu n*f n) := by
  simp only [multiples,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro n hn
  calc
    _ = (∑ a ∈ inner B, if a∣n then mu a else 0)*f n := by
      simp only [sum_mul,ite_mul,zero_mul]
    _ = _ := by rw [local_cancel hB hn]; ring

def weighted (s v : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ a ∈ s, mu a * ∑ b ∈ v, mu b * f a b

theorem double_transfer {B : ℕ} (hB : 2≤B) (f : ℕ → ℕ → ℝ) :
    weighted (inner B) (inner B)
      (fun a b => ∑ n ∈ multiples B a, ∑ m ∈ multiples B b, f n m) =
    weighted (outer B) (outer B) f := by
  unfold weighted
  have row (a : ℕ) : (∑ b ∈ inner B, mu b * ∑ n ∈ multiples B a, ∑ m ∈ multiples B b, f n m) =
      ∑ n ∈ multiples B a, -(∑ m ∈ outer B, mu m*f n m) := by
    simp_rw [mul_sum (s:=multiples B a)]
    rw [sum_comm]
    exact sum_congr rfl (fun n _ => linear_transfer hB (f n))
  simp_rw [row]
  rw [linear_transfer hB]
  simp

private lemma rectangle_eq (t : ℕ) (s v : Finset ℕ) :
    rectangle t s v mu = weighted s v (fun n m => K (t/(n*m))) := by
  simp only [weighted,rectangle,mul_sum,mul_assoc]

def completed (t B : ℕ) : ℝ :=
  5/2*(∑ n ∈ outer B, mu n)^2 +
    4/3*(∑ n ∈ (outer B).filter (low t B), mu n)^2

theorem outer_paid {t B : ℕ} (hB : 2≤B) :
    rectangle t (outer B) (outer B) mu + weighted (inner B) (inner B) (charge t B) =
      completed t B := by
  unfold charge
  rw [double_transfer hB,rectangle_eq]
  have combine (s : Finset ℕ) (f g : ℕ → ℕ → ℝ) :
      weighted s s f + weighted s s g = weighted s s (fun n m => f n m + g n m) := by
    simp only [weighted,mul_add,sum_add_distrib]
  rw [combine]
  simp only [missing,add_sub_cancel]
  unfold completed weighted target
  simp only [sum_filter,sq,sum_mul,mul_sum,mul_add,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    ring
  · apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    by_cases hn : low t B n <;> by_cases hm : low t B m <;> simp [hn,hm]
    ring

def leftover (t B : ℕ) :=
  weighted (inner B) (inner B) (fun a b => K (t/(a*b))-charge t B a b) +
    rectangle t (inner B) (outer B) mu + rectangle t (outer B) (inner B) mu

/-- Each ordered pair occurs exactly once in the full signed balance. -/
theorem full_decomposition {t B : ℕ} (root : t.sqrt=B) (hB : 2≤B) :
    Q t = completed t B + leftover t B := by
  have split (f : ℕ → ℝ) : (∑ a ∈ I B,f a) =
      (∑ a ∈ inner B, f a) + ∑ a ∈ outer B, f a :=
    (sum_Ioc_consecutive f (Nat.zero_le (B/2)) (Nat.div_le_self B 2)).symm
  have box : Q t = rectangle t (inner B) (inner B) mu + rectangle t (inner B) (outer B) mu +
      rectangle t (outer B) (inner B) mu + rectangle t (outer B) (outer B) mu := by
    simp only [Q,root,rectangle,split,sum_add_distrib]
    ring
  rw [box,← outer_paid hB]
  unfold leftover
  rw [rectangle_eq t (inner B) (inner B)]
  simp only [weighted,mul_sub,sum_sub_distrib]
  ring

theorem upper_from_leftover {t B : ℕ} (root : t.sqrt=B) (hB : 2≤B) :
    R t ≤ -leftover t B := by
  rw [full_signed_identity,full_decomposition root hB]
  have good : 0≤completed t B := by unfold completed; positivity
  linarith [(DivisorPair.diagonal_sqrt t).1]

/-- Keep both mixed orientations in a kernel acting solely on inner Möbius coordinates. -/
def reducedKernel (t B a b : ℕ) :=
  K (t/(a*b)) - charge t B a b -
    (∑ n ∈ multiples B b, K (t/(a*n))) - ∑ n ∈ multiples B a, K (t/(n*b))

private lemma mixed (t B : ℕ) (hB : 2≤B) :
    rectangle t (inner B) (outer B) mu =
      -weighted (inner B) (inner B) (fun a b => ∑ n ∈ multiples B b, K (t/(a*n))) := by
  rw [rectangle_eq]
  unfold weighted
  simp_rw [linear_transfer hB]
  simp

private lemma transpose (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    weighted s s f = weighted s s (fun a b => f b a) := by
  simp only [weighted,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem inner_only (t B : ℕ) (hB : 2≤B) :
    leftover t B = weighted (inner B) (inner B) (reducedKernel t B) := by
  have sym : rectangle t (outer B) (inner B) mu = rectangle t (inner B) (outer B) mu := by
    unfold rectangle
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [Nat.mul_comm b a]
    ring
  have tr := transpose (inner B) (fun a b => ∑ n ∈ multiples B b, K (t/(a*n)))
  have tr' : weighted (inner B) (inner B) (fun a b => ∑ n ∈ multiples B b, K (t/(a*n))) =
      weighted (inner B) (inner B) (fun a b => ∑ n ∈ multiples B a, K (t/(n*b))) := by
    convert tr using 1
    simp only [Nat.mul_comm]
  unfold leftover
  rw [sym,mixed t B hB]
  unfold reducedKernel
  simp only [weighted,mul_sub,sum_sub_distrib] at tr' ⊢
  linarith

end OuterPayment
