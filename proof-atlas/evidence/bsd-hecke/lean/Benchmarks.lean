import Std
namespace Benchmarks
-- Affine coordinates modulo five and in F5[u]/(u² - 2). Include one point at infinity.
abbrev Pair := Nat × Nat
def elems := (List.range 5).flatMap fun a => (List.range 5).map fun b => (a,b)
def mul (x y : Pair) : Pair :=
  ((x.1*y.1 + 2*x.2*y.2)%5,(x.1*y.2+x.2*y.1)%5)
def plus (x y : Pair) (k : Nat) : Pair :=
  ((x.1 + k*y.1)%5,(x.2+k*y.2)%5)
def points (xs : List Pair) (h : Nat) :=
  1 + ((xs.map fun x => (xs.filter fun y =>
     plus (mul y y) y h == plus (mul (mul x x) x) x 4).length).sum)

theorem nonsquare : ∀ x : Fin 5, x.val^2%5 ≠ 2 := by decide
def base := (List.range 5).map fun a => (a,0)
theorem base_counts : points base 0 = 8 ∧ points base 1 = 8 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem ext_counts : points elems 0 = 32 ∧ points elems 1 = 32 := by decide +kernel

-- The ordinary coefficient differs from the logarithmic trace at the square.
theorem readout (h : Nat) (e : h=0 ∨ h=1) :
    let a := (6:Int) - points base h
    a*a - 5 = -1 ∧ a*a - 10 = 26 - (points elems h : Int) ∧ a*a - 10 = -6 := by
  rcases e with rfl|rfl
  · rw [base_counts.1,ext_counts.1]; decide
  · rw [base_counts.2,ext_counts.2]; decide

theorem rz1_square (x y : Int) (h : y^2 = x^3 - x) :
    (x^2 + 1)^2 - 4*y^2 = (x^2-2*x-1)^2 ∧
    (x^2 + 1)^2 + 4*y^2 = (x^2+2*x-1)^2 := by
  rw [h]
  constructor <;> grind

-- Integer consequences only. These do not prove the analytic interval hypotheses.
theorem rz1_integer (q : Nat) (lo : 2^256-2 ≤ 2^256*q)
    (hi : 2^256*q ≤ 2^256+1) : q=1 := by omega
theorem curve37_integer (q : Nat) (lo : 0 < q) (hi : 20*q < 31) : q=1 := by omega
#print axioms nonsquare
#print axioms base_counts
#print axioms ext_counts
#print axioms readout
#print axioms rz1_square
#print axioms rz1_integer
#print axioms curve37_integer
end Benchmarks
