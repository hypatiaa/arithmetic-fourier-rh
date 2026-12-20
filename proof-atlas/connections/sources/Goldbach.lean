import Mathlib
namespace FVLT.Goldbach
open Finset
noncomputable section

def reps (N : ℕ) := (range (N/2+1)).filter fun p => p.Prime ∧ (N-p).Prime
def ordered (N : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ (N-p).Prime

theorem rep_iff {p N : ℕ} : p ∈ reps N ↔ p ≤ N/2 ∧ p.Prime ∧ (N-p).Prime := by
  simp [reps]

theorem complement {p N : ℕ} (h : p ∈ ordered N) :
    N-p ∈ ordered N ∧ N-(N-p) = p := by
  simp only [ordered,mem_filter,mem_range] at *
  have he : N-(N-p) = p := by omega
  exact ⟨⟨by omega,h.2.2,by rw [he]; exact h.2.1⟩,he⟩

theorem coverage (N : ℕ) : (reps N).Nonempty ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨hl,hp,hq⟩ := rep_iff.mp h
    exact ⟨p,N-p,hp,hq,by omega⟩
  · rintro ⟨p,q,hp,hq,h⟩
    by_cases hl : p ≤ N/2
    · exact ⟨p,rep_iff.mpr ⟨hl,hp,by rwa [show N-p=q by omega]⟩⟩
    · exact ⟨q,rep_iff.mpr ⟨by omega,hq,by rwa [show N-q=p by omega]⟩⟩

theorem diagonal {p N : ℕ} (h : p ∈ ordered N) :
    p.Coprime N ↔ p ≠ N-p := by
  simp only [ordered,mem_filter,mem_range] at h
  have he : N = p+(N-p) := by omega
  conv => lhs; rw [he]
  rw [Nat.coprime_comm,Nat.coprime_self_add_left,Nat.coprime_comm]
  exact (Nat.coprime_primes h.2.1 h.2.2)

def phase (x : ℝ) := Complex.exp (x * Complex.I)
def angle (N p : ℕ) (s : ℝ) := 2 * Real.pi * p * s / N
def carrier (s : ℝ) := phase (Real.pi*s)
def trajectory (N : ℕ) (s : ℝ) :=
  ∑ p ∈ reps N, (phase (angle N p s) + phase (angle N (N-p) s))
def amplitude (N : ℕ) (s : ℝ) :=
  2 * ∑ p ∈ reps N, Real.cos (Real.pi*s - angle N p s)

theorem centered (x y : ℝ) :
    phase (x-y) + phase (x+y) = phase x * 2 * (Real.cos y : ℂ) := by
  unfold phase
  rw [Complex.ofReal_sub,Complex.ofReal_add,sub_mul,add_mul,sub_eq_add_neg,
    Complex.exp_add,Complex.exp_add,Complex.ofReal_cos,Complex.cos]
  ring_nf

theorem pair {N p : ℕ} (hn : 0 < N) (hp : p ≤ N) (s : ℝ) :
    phase (angle N p s) + phase (angle N (N-p) s) =
      carrier s * 2 * (Real.cos (Real.pi*s-angle N p s) : ℂ) := by
  unfold carrier
  rw [← centered,sub_sub_cancel]
  congr 2
  unfold angle
  rw [Nat.cast_sub hp]
  field_simp
  ring

theorem factor {N : ℕ} (hn : 0 < N) (s : ℝ) :
    trajectory N s = carrier s * (amplitude N s : ℂ) := by
  unfold trajectory amplitude
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum,← mul_assoc,mul_sum]
  refine sum_congr rfl fun p hp => pair hn ?_ s
  have := (rep_iff.mp hp).1
  omega

theorem zero_spin (N : ℕ) : trajectory N 0 = 2 * ((reps N).card : ℂ) := by
  simp [trajectory,phase,angle,mul_comm]
  ring

theorem empty_guard {N : ℕ} (h : reps N = ∅) (s : ℝ) : trajectory N s = 0 := by
  simp [trajectory,h]

def support (N : ℕ) := N.primeFactors.filter (fun p => 2 < p)
def gauge (N : ℕ) : ℚ := ∏ p ∈ support N, ((p:ℚ)-1)/(p-2)
theorem gauge_lower (N : ℕ) : 1 ≤ gauge N := by
  refine one_le_prod₀ fun p hp => ?_
  have h : (2:ℚ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith : (0:ℚ) < p-2)]
  linarith

theorem gauge_radical (N : ℕ) : gauge (∏ p ∈ support N, p) = gauge N := by
  have he : support (∏ p ∈ support N, p) = support N := by
    unfold support
    rw [Nat.primeFactors_prod]
    · simp
    · exact fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  unfold gauge
  rw [he]

def diag (N : ℕ) := ((ordered N).filter (fun p => p = N-p)).card

theorem count (N : ℕ) : (ordered N).card + diag N = 2 * (reps N).card := by
  let S := ordered N
  have he : S.filter (fun p => p ≤ N-p) = reps N := by
    ext p
    simp only [S,ordered,mem_filter,mem_range,rep_iff]
    constructor
    · rintro ⟨⟨_,hp,hq⟩,hl⟩
      exact ⟨by omega,hp,hq⟩
    · rintro ⟨hl,hp,hq⟩
      exact ⟨⟨by omega,hp,hq⟩,by omega⟩
  have hsym : (S.filter (fun p => p ≤ N-p)).card = (S.filter (fun p => N-p ≤ p)).card := by
    apply card_bij' (fun p _ => N-p) (fun p _ => N-p)
    all_goals
      intro p hp
      obtain ⟨hm,hl⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := complement hm
      first | exact hy | exact mem_filter.mpr ⟨hx,by omega⟩
  have hu := card_union_add_card_inter (S.filter (fun p => p ≤ N-p)) (S.filter (fun p => N-p ≤ p))
  rw [← filter_or,← filter_and] at hu
  simp only [le_total,filter_true,le_antisymm_iff.symm] at hu
  rw [← he,two_mul,hsym]
  exact hu.trans (by rw [hsym])

theorem bridge (N : ℕ) :
    trajectory N 0 = ((ordered N).card : ℂ) + diag N := by
  rw [zero_spin]
  exact_mod_cast (count N).symm

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem at_integer (m : ℤ) : carrier m = (-1:ℂ)^m := by
  unfold carrier phase
  rw [Complex.ofReal_mul,Complex.ofReal_intCast,mul_comm (↑Real.pi : ℂ),mul_assoc,
    Complex.exp_int_mul,Complex.exp_pi_mul_I]

theorem conjugate {N p : ℕ} (hn : 0 < N) (hp : p ≤ N) (m : ℤ) :
    phase (angle N (N-p) m) = star (phase (angle N p m)) := by
  have he : angle N (N-p) m = Real.pi*m + Real.pi*m + -angle N p m := by
    unfold angle
    rw [Nat.cast_sub hp]
    field_simp
    ring
  rw [he,phase_add,phase_add,← show carrier m = phase (Real.pi*m) from rfl,at_integer,
    ← mul_zpow]
  unfold phase
  rw [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp

theorem integer_real {N : ℕ} (hn : 0 < N) (m : ℤ) :
    (trajectory N m).im = 0 := by
  rw [factor hn,at_integer]
  have h : (-1:ℂ)^m = (((-1:ℝ)^m : ℝ) : ℂ) := by simp
  rw [h,← Complex.ofReal_mul,Complex.ofReal_im]

theorem half_imaginary {N : ℕ} (hn : 0 < N) (m : ℤ) :
    (trajectory N (m+1/2)).re = 0 := by
  have hc : carrier (m+1/2) = carrier m * Complex.I := by
    unfold carrier
    rw [mul_add,phase_add]
    congr 1
    unfold phase
    push_cast
    rw [show (↑Real.pi:ℂ) * (1/2) * Complex.I = ↑Real.pi / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  rw [factor hn,hc,at_integer]
  have h : (-1:ℂ)^m = (((-1:ℝ)^m : ℝ) : ℂ) := by simp
  rw [h]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im]
  ring

theorem at_ten : (ordered 10).card = 3 ∧ diag 10 = 1 ∧ (reps 10).card = 2 := by
  decide

def units (N : ℕ) := (Ico 1 N).filter (fun p => p.Coprime N)
def low (N : ℕ) := (units N).filter (fun p => p < N-p)
def reference (N : ℕ) (s : ℝ) := ∑ p ∈ units N, phase (angle N p s)

theorem unit_swap {N p : ℕ} (h : p ∈ units N) : N-p ∈ units N := by
  simp only [units,mem_filter,mem_Ico] at *
  refine ⟨⟨by omega,by omega⟩,?_⟩
  have he : N = p+(N-p) := by omega
  conv => rhs; rw [he]
  rw [Nat.coprime_comm,add_comm,Nat.coprime_self_add_left]
  exact (Nat.coprime_sub_self_right (by omega : p ≤ N)).mpr h.2

theorem no_middle {N p : ℕ} (hn : 2 < N) (h : p ∈ units N) : p ≠ N-p := by
  simp only [units,mem_filter,mem_Ico] at h
  intro he
  have hd : p ∣ N := ⟨2,by omega⟩
  have h1 := h.2
  rw [Nat.Coprime,Nat.gcd_eq_left hd] at h1
  omega

theorem reference_factor {N : ℕ} (hn : 2 < N) (s : ℝ) :
    reference N s = carrier s * (2 * ∑ p ∈ low N, (Real.cos (Real.pi*s-angle N p s) : ℂ)) := by
  have hh : (units N).filter (fun p => ¬p < N-p) = (low N).image (fun p => N-p) := by
    ext p
    constructor
    · intro h
      obtain ⟨hu,hp⟩ := mem_filter.mp h
      have hl := (mem_Ico.mp (mem_filter.mp hu).1).2
      have he := no_middle hn hu
      exact mem_image.mpr ⟨N-p,mem_filter.mpr ⟨unit_swap hu,by omega⟩,by omega⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨hu,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨unit_swap hu,by omega⟩
  have hi : Set.InjOn (fun p => N-p) ↑(low N) := by
    intro a ha b hb h
    have hl : a < N-a := (mem_filter.mp ha).2
    have hr : b < N-b := (mem_filter.mp hb).2
    change N-a = N-b at h
    omega
  rw [reference,← sum_filter_add_sum_filter_not (units N) (fun p => p < N-p),hh,sum_image hi]
  change (∑ p ∈ low N, phase (angle N p s)) + _ = _
  rw [← sum_add_distrib,← mul_assoc,mul_sum]
  exact sum_congr rfl fun p hp => pair (by omega) (by
    have : p < N-p := (mem_filter.mp hp).2
    omega) s

theorem reference_two (s : ℝ) : reference 2 s = carrier s := by
  rw [reference,show units 2 = {1} by decide,sum_singleton,carrier,angle]
  push_cast
  ring_nf

def ramanujan (N : ℕ) (m : ℤ) : ℂ :=
  ∑ k ∈ units N, Complex.exp ((↑(angle N k m) : ℂ) * Complex.I)

theorem reference_integer (N : ℕ) (m : ℤ) : reference N m = ramanujan N m := rfl

def primeBit (k : ℕ) : ℕ := if k.Prime then 1 else 0

theorem convolution (N : ℕ) :
    ∑ p ∈ range (N+1), primeBit p * primeBit (N-p) = (ordered N).card := by
  have he : (ordered N).card = ∑ _p ∈ ordered N, (1:ℕ) := by simp
  rw [he,ordered,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold primeBit
  split_ifs <;> simp_all

end
end FVLT.Goldbach
