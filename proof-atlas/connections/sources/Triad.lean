import Torus

noncomputable section
namespace FVLT.BSD
open Goldbach

/-- Pair at target 2m and spin s, symmetric triple at target 3m and spin 3s.
    This transports phases. Membership of the middle prime is a separate test. -/
theorem transport (p q m : ℕ) (hm : 0 < m) (hs : p+q = 2*m) (s : ℝ) :
    let a := phase (angle (2*m) p s)
    let b := phase (angle (2*m) q s)
    a^2 + a*b + b^2 = phase (angle (3*m) p (3*s)) +
      phase (angle (3*m) m (3*s)) + phase (angle (3*m) q (3*s)) := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hs' : (p:ℝ) + q = 2*m := by exact_mod_cast hs
  have dbl (i : ℕ) : angle (2*m) i s + angle (2*m) i s = angle (3*m) i (3*s) := by
    unfold angle
    push_cast
    field_simp
    ring
  have mid : angle (2*m) p s + angle (2*m) q s = angle (3*m) m (3*s) := by
    unfold angle
    push_cast
    rw [← add_div, ← add_mul, ← mul_add, hs']
    field_simp
  dsimp only
  rw [pow_two, pow_two, ← phase_add, ← phase_add, ← phase_add, dbl, dbl, mid]

theorem tenToFifteen (s : ℝ) :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧
    (let a := phase (angle 10 3 s)
     let b := phase (angle 10 7 s)
     a^2 + a*b + b^2 = phase (angle 15 3 (3*s)) +
       phase (angle 15 5 (3*s)) + phase (angle 15 7 (3*s))) :=
  ⟨by decide, by decide, by decide, transport 3 7 5 (by decide) (by decide) s⟩

end FVLT.BSD
