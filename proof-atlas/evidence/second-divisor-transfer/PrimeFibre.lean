import SecondTransfer
open Finset
noncomputable section
namespace SecondTransfer.PrimeFibre
open DivisorPair OuterPayment

def core (B p : ℕ) := 4*p≤B ∧ B<5*p

private lemma images {B p : ℕ} (hp : core B p) :
    multiples (B/2) p = {2*p} ∧ multiples B p = {3*p,4*p} ∧ multiples B (2*p) = {4*p} := by
  obtain ⟨lo,hi⟩ := hp
  have hpos : 0 < p := by omega
  have aux (k : ℕ) (h : p*k≤B) : k<5 := by
    by_contra! hh
    have := Nat.mul_le_mul_left p hh
    omega
  constructor
  · ext n
    simp only [multiples,outer,mem_filter,mem_Ioc,mem_singleton]
    constructor
    · rintro ⟨⟨a,b⟩,⟨k,rfl⟩⟩
      have := aux k (by omega)
      interval_cases k <;> simp_all <;> omega
    · rintro rfl
      exact ⟨⟨by omega,by omega⟩,⟨2,by ring⟩⟩
  constructor
  · ext n
    simp only [multiples,outer,mem_filter,mem_Ioc,mem_insert,mem_singleton]
    constructor
    · rintro ⟨⟨a,b⟩,⟨k,rfl⟩⟩
      have := aux k b
      interval_cases k <;> simp_all <;> omega
    · rintro (rfl|rfl)
      · exact ⟨⟨by omega,by omega⟩,⟨3,by ring⟩⟩
      · exact ⟨⟨by omega,by omega⟩,⟨4,by ring⟩⟩
  · ext n
    simp only [multiples,outer,mem_filter,mem_Ioc,mem_singleton]
    constructor
    · rintro ⟨⟨a,b⟩,⟨k,rfl⟩⟩
      have h : 2*k<5 := aux (2*k) (by linear_combination b)
      have : k=2 := by
        have : k≤2 := by omega
        interval_cases k <;> simp_all
        omega
      rw [this]; ring
    · rintro rfl
      exact ⟨⟨by omega,by omega⟩,⟨2,by ring⟩⟩

/-- Distinct lifts through the two levels cancel the duplicate 4p. -/
theorem twice_pull {B p : ℕ} (hp : core B p) (f : ℕ → ℝ) :
    pull (B/2) p (fun n => pull B n f) = f p - f (2*p) - f (3*p) := by
  obtain ⟨a,b,c⟩ := images hp
  have ne : 3*p ≠ 4*p := by have := hp.2; omega
  simp [pull,a,b,c,ne]
  ring

def h : ℝ := -567299/720720

private lemma k1 : K 1 = 1 := by
  rw [K_eq,show I 1={1} by decide]
  norm_num

private lemma k2 : K 2 = (2/1+1/2:ℝ) := by
  rw [K_eq,show I 2={1,2} by decide]
  norm_num

private lemma k4 : K 4 = (4/1+2/2+1/3+1/4:ℝ) := by
  rw [K_eq,show I 4={1,2,3,4} by decide]
  norm_num

private lemma k5 : K 5 = (5/1+2/2+1/3+1/4+1/5:ℝ) := by
  rw [K_eq,show I 5={1,2,3,4,5} by decide]
  norm_num

private lemma k8 : K 8 = (8/1+4/2+2/3+2/4+1/5+1/6+1/7+1/8:ℝ) := by
  rw [K_eq,show I 8={1,2,3,4,5,6,7,8} by decide]
  norm_num

private lemma k16 : K 16 = (16/1+8/2+5/3+4/4+3/5+2/6+2/7+2/8+1/9+1/10+1/11+1/12+1/13+1/14+1/15+1/16:ℝ) := by
  rw [K_eq,show I 16={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16} by decide]
  norm_num

theorem restored_entry {B t a b : ℕ} (ha : core B a) (hb : core B b)
    (hq : t/(a*b)=16) :
    compress (B/2) (compress B (fun i j => K (t/(i*j)))) a b = h := by
  obtain ⟨al,am,an⟩ := images ha
  obtain ⟨bl,bm,bn⟩ := images hb
  have ne₁ : 3*a≠4*a := by have := ha.2; omega
  have ne₂ : 3*b≠4*b := by have := hb.2; omega
  have q (i j : ℕ) : t/((i*a)*(j*b)) = 16/(i*j) := by
    rw [show (i*a)*(j*b)=(a*b)*(i*j) by ring,← Nat.div_div_eq_div_mul,hq]
  simp only [compress,pull,al,am,an,bl,bm,bn,sum_singleton,
    sum_insert (show 3*a∉({4*a}:Finset ℕ) by simpa using ne₁),
    sum_insert (show 3*b∉({4*b}:Finset ℕ) by simpa using ne₂)]
  ring_nf
  -- Normalize the nine surviving products using the common quotient.
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at q ⊢
  have e1 := q 1 1
  have e2 := q 1 2
  have e3 := q 1 3
  have e4 := q 2 2
  have e6 := q 2 3
  have e9 := q 3 3
  norm_num at e1 e2 e3 e4 e6 e9
  norm_num [e1,e2,e3,e4,e6,e9,k1,k2,k4,k5,k8,k16,h]

theorem negative_prime_entry (p : ℕ) (hp : p.Prime) :
    compress ((4*p)/2) (compress (4*p) (fun i j => K ((16*(p*p))/(i*j)))) p p < 0 := by
  have pos := hp.pos
  have c : core (4*p) p := ⟨le_rfl,by omega⟩
  rw [restored_entry c c (Nat.mul_div_cancel _ (Nat.mul_pos pos pos))]
  norm_num [h]

#print axioms twice_pull
#print axioms restored_entry
#print axioms negative_prime_entry
end SecondTransfer.PrimeFibre
