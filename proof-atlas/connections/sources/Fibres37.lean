import Central37
namespace FVLT.Curve37
open WeierstrassCurve
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def fibre (x : ZMod p) := { y : ZMod p // y^2+y=x^3-x }
def rhs (x : ZMod p) := 4*x^3+1-4*x

theorem residueValue (x : ℕ) (hx : x < p) :
    (rhs (x:ZMod p)).val = (4*x^3+1+4*p-4*x)%p := by
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_sub (by omega : 4*x ≤ 4*x^3+1+4*p)]
  push_cast
  simp [rhs]

theorem residueSquare (z : ZMod p) :
    ((List.range p).any (fun y => y*y%p == z.val)) = true ↔ ∃ t : ZMod p, t^2 = z := by
  simp only [List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨y,_,h⟩
    refine ⟨y,ZMod.val_injective p ?_⟩
    rw [sq,← Nat.cast_mul,ZMod.val_natCast,h]
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,t.val_lt,by rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,sq]⟩

theorem fibreCount (x : ℕ) (hx : x < p) (hp : p ≠ 2) :
    (Nat.card (fibre (x:ZMod p)) : ℤ) = 1 + chi p x := by
  classical
  have two : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod p) (n:=2),Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h)
  let z := rhs (x:ZMod p)
  have t (y : ZMod p) : y^2+y=(x:ZMod p)^3-x ↔ (2*y+1)^2=z := by
    unfold z rhs
    constructor
    · intro e; linear_combination 4*e
    · intro e
      apply mul_left_cancel₀ (pow_ne_zero 2 two)
      linear_combination e
  let e : fibre (x:ZMod p) ≃ {u : ZMod p // u^2=z} := {
    toFun y := ⟨2*y.val+1,(t _).mp y.property⟩
    invFun u := ⟨(u.val-1)/2,(t _).mpr (by rw [mul_div_cancel₀ _ two,sub_add_cancel]; exact u.property)⟩
    left_inv y := by apply Subtype.ext; dsimp; field_simp; ring
    right_inv u := by apply Subtype.ext; dsimp; field_simp; ring }
  rw [Nat.card_congr e]
  unfold chi
  rw [← residueValue x hx]
  change _ = 1 + (if z.val = 0 then 0 else if (List.range p).any (fun y => y*y%p == z.val) then 1 else -1)
  have c : Nat.card {u : ZMod p // u^2=z} =
      (Finset.univ.filter (fun u : ZMod p => u^2=z)).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [c]
  by_cases hz : z = 0
  · have h0 : Finset.univ.filter (fun v : ZMod p => v^2=z) = {0} := by ext v; simp [hz]
    rw [h0]; simp [hz]
  have hv : z.val ≠ 0 := fun h => hz (ZMod.val_injective p (by simpa using h))
  rw [ite_eq_right hv]
  split
  · rename_i s
    obtain ⟨u,hu⟩ := (residueSquare z).mp s
    have un : u ≠ -u := by
      intro he
      have h : 2*u=0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr he
      exact hz (by rw [← hu,(mul_eq_zero.mp h).resolve_left two];simp)
    have he : Finset.univ.filter (fun v : ZMod p => v^2=z) = {u,-u} := by
      ext v
      simp [← hu,sq_eq_sq_iff_eq_or_eq_neg]
    rw [he]; simp [un]
  · rename_i s
    have he : Finset.univ.filter (fun v : ZMod p => v^2=z) = ∅ := by
      ext v
      simp [show v^2 ≠ z from fun h => s ((residueSquare z).mpr ⟨v,h⟩)]
    simp [he]
#print axioms fibreCount
end
end FVLT.Curve37
