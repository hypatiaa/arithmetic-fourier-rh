import Std

/- Independent local part of the two-twist comparison. No appeal to a rank oracle. -/
namespace Replay
def step (a d : Int) : Nat → Int
 | 0 => 1
 | 1 => a
 | n+2 => a * step a d (n+1) - d * step a d n

theorem twist (a d e : Int) (he : e*e = 1) (j : Nat) :
    step (e*a) d j = e^j * step a d j := by
  match j with
  | 0 => simp [step]
  | 1 => rw [step,step,Int.pow_succ,Int.pow_zero,Int.one_mul]
  | n+2 =>
    conv => rhs; arg 2; rw [step]
    rw [step, twist a d e he n, twist a d e he (n+1),
        Int.pow_succ e (n+1), Int.pow_succ e n]
    grind

theorem squareCorrection (a d : Int) :
    step a d 2 - d = a*a - 2*d := by
  simp [step]
  grind

-- Character on residues, including the necessary even gate.
def gate (k : Nat) : Int :=
  match k % 8 with
  | 1 | 7 => 1
  | 3 | 5 => -1
  | _ => 0

theorem gate_mul (i j : Nat) : gate (i*j) = gate i * gate j := by
  unfold gate
  rw [Nat.mul_mod]
  have h : ∀ a b : Fin 8, gate (a.val*b.val) = gate a.val * gate b.val := by decide
  have t := h ⟨i%8,Nat.mod_lt _ (by decide)⟩ ⟨j%8,Nat.mod_lt _ (by decide)⟩
  simpa [gate,Nat.mod_mod] using t

theorem gate_odd (k : Nat) (h : k%2=1) : gate k * gate k = 1 := by
  have t : ∀ i : Fin 8, i.val%2=1 → gate i.val * gate i.val = 1 := by decide
  have h' : (k%8)%2 = 1 := by omega
  simpa [gate,Nat.mod_mod] using t ⟨k%8,Nat.mod_lt _ (by decide)⟩ h'

-- At each good odd prime, once the trace switch is established, every local
-- Euler coefficient transforms by the character evaluated at the index.
theorem localTwist (a b d : Int) (p j : Nat) (odd : p%2=1) (h : b=gate p*a) :
    step b d j = gate (p^j) * step a d j := by
  have eq : gate (p^j) = gate p ^ j := by
    induction j with
    | zero => simp [gate]
    | succ n ih => rw [Nat.pow_succ, gate_mul, ih, Int.pow_succ]
  rw [h, eq]
  exact twist a d _ (gate_odd _ odd) j

-- Counting both signs of nonzero coordinates in the box [-4,4]^3.
def weight (x : Nat) := if x = 0 then 1 else 2
def cnt (t u : Nat) :=
  ((List.range 5).map fun x =>
    ((List.range 5).map fun y =>
      ((List.range 5).map fun z =>
        if x*x+t*y*y+u*z*z = 17 then weight x * weight y * weight z else 0).sum).sum).sum

theorem box (x y z t u : Nat) (ht : 1 ≤ t) (hu : 1 ≤ u)
    (h : x*x + t*y*y + u*z*z = 17) : x < 5 ∧ y < 5 ∧ z < 5 := by
  have aux : ∀ v : Nat, v*v ≤ 17 → v < 5 := by
    intro v hv
    apply Nat.lt_of_not_ge
    intro h'
    have b := Nat.mul_le_mul h' h'
    omega
  have hy := Nat.mul_le_mul_right (y*y) ht
  have hz := Nat.mul_le_mul_right (z*z) hu
  rw [Nat.mul_assoc t,Nat.mul_assoc u] at h
  exact ⟨aux x (by omega),aux y (by omega),aux z (by omega)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem tunnell_counts : cnt 2 8 = 16 ∧ cnt 2 32 = 4 ∧ cnt 4 8 = 8 ∧ cnt 4 32 = 4 := by
  decide +kernel

theorem triangle34 : 17^2 + (6*24)^2 = 145^2 ∧ 17*24 = 2*6*34 := by decide

theorem witnesses34 :
    ((48:Int)^2 = (-2)^3 - 34^2*(-2)) ∧
    ((120:Int)^2 = (-16)^3 - 34^2*(-16)) ∧
    ((289:Int)^2 = 17^3 + 4*34^2*17) := by decide

-- Obstruction on the two outstanding dual squareclasses, modulo 16.
def blocked (d : Nat) : Prop := ∀ u v w : Fin 16,
    u.val%2 = 1 ∨ v.val%2 = 1 →
    (d*u.val^4 + (4*34^2/d)*v.val^4)%16 ≠ w.val^2%16
set_option maxHeartbeats 8000000 in
theorem obstruction : blocked 2 ∧ blocked 34 := by
  unfold blocked
  decide +kernel

-- Identified in the hidden-column trial. Its support hypothesis matters.
theorem residue_formula (k : Nat) (a b : Int) (support : a ≠ 0 → k%4 = 1)
    (switch : b = gate k * a) :
    2*b = (3 - (k%8 : Nat) : Int)*a ∧ 2*a = (3 - (k%8 : Nat) : Int)*b := by
  subst b
  by_cases ha : a = 0
  · simp [ha]
  have h := support ha
  have ht : k%8 = 1 ∨ k%8 = 5 := by omega
  rcases ht with h1|h5
  · unfold gate
    rw [h1]
    simp
  · unfold gate
    rw [h5]
    simp
    grind

theorem norm_support (a b : Nat) (ha : a%2=1) (hb : b%2=0) :
    (a*a + b*b)%4 = 1 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod b]
  have h : a%4=1 ∨ a%4=3 := by omega
  have g : b%4=0 ∨ b%4=2 := by omega
  rcases h with h|h <;> rcases g with g|g <;> rw [h,g] <;> decide

#print axioms residue_formula
#print axioms norm_support
#print axioms localTwist
#print axioms squareCorrection
#print axioms box
#print axioms tunnell_counts
#print axioms triangle34
#print axioms witnesses34
#print axioms obstruction
end Replay
