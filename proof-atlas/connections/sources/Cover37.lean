import UnitFilter37
import HalfComparison37
namespace FVLT.Curve37.Two
open WeierstrassCurve FVLT.BSD
noncomputable section
abbrev K37 := IntermediateField.adjoin ℚ ({high} : Set ℝ)
def r37 : K37 := ⟨high,IntermediateField.mem_adjoin_simple_self ℚ high⟩
theorem root37 : 4*r37^3-4*r37+1 = 0 := by
  apply Subtype.ext
  exact rootSpec.2.2.1

theorem embeddedTest (Q : E.Point) :
    (∃ R, Q = (2:ℕ) • R) ↔ ∃ z : K37, classValue r37 Q = z^2 := by
  rw [← parityKernel]
  exact cubicTest r37 root37 K37.val.toRingHom rfl Q

def Label := {t : Bool × Bool × Bool // realAllowed t.1 t.2.1 t.2.2}
def label (c : Bool) : Label := ⟨(false,false,c),(filterUnits _ _ _).mpr ⟨rfl,rfl⟩⟩

theorem exhausted (x : Label) : x = label false ∨ x = label true := by
  obtain ⟨⟨a,b,c⟩,h⟩ := x
  obtain ⟨rfl,rfl⟩ := (filterUnits a b c).mp h
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem labelCount : Nat.card Label = 2 := by
  have bij : Function.Bijective label := by
    constructor
    · exact fun _ _ e => congrArg (fun x : Label => x.val.2.2) e
    · intro x
      rcases exhausted x with h|h
      · exact ⟨false,h.symm⟩
      · exact ⟨true,h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective label bij)]
  simp

def value (x : Label) : K37 := unitRep x.val.1 x.val.2.1 x.val.2.2 r37

theorem rationalLabels (x : Label) :
    ∃ Q : E.Point, ∃ z : K37, z ≠ 0 ∧ classValue r37 Q = value x * z^2 := by
  rcases exhausted x with rfl|rfl
  · exact ⟨0,1,one_ne_zero,by simp [value,label,unitRep,classValue]⟩
  · have eq : classValue r37 P = value (label true) * (2*r37^2+2*r37-1)^2 := by
      simpa [P,affineValue,value,label,unitRep] using oddUnit r37 root37
    refine ⟨P,_,?_,eq⟩
    intro e
    exact classNe r37 root37 P (by rw [eq,e]; ring)

theorem distinctLabels : ¬ ∃ z : K37, value (label true) = z^2 := by
  rintro ⟨z,h⟩
  simp [value,label,unitRep] at h
  have eq : classValue r37 P = (z*(2*r37^2+2*r37-1))^2 := by
    rw [P,affineValue,Rat.cast_zero,zero_sub,oddUnit r37 root37,h,mul_pow]
  have a := (parityKernel P).mpr ((embeddedTest P).mpr ⟨_,eq⟩)
  simp [parityP] at a

/-- The outstanding descent comparison. A covering has an allowed label.
Equal labels identify the same element in the descent group. -/
structure CoveringData where
  S : Type
  [groupS : AddCommGroup S]
  δ : E.Point →+ S
  π : S →+ Sha
  kernel : ∀ Q, δ Q = 0 ↔ ∃ R, Q = (2:ℕ) • R
  exactAtS : π.ker = δ.range
  lifts : ∀ x, (2:ℕ) • x = 0 → x ∈ π.range
  f : S → K37
  separates : ∀ s t (x y : K37), x ≠ 0 → y ≠ 0 → f s * x^2 = f t * y^2 → s = t
  reduce : ∀ s, ∃ a b c : Bool, realAllowed a b c ∧
    ∃ z : K37, z ≠ 0 ∧ f s = unitRep a b c r37 * z^2

theorem tagExists (d : CoveringData) : Nonempty (d.S ↪ Label) := by
  classical
  have rep (s : d.S) : ∃ l : Label, ∃ z : K37, z ≠ 0 ∧ d.f s = value l * z^2 := by
    obtain ⟨a,b,c,h,t⟩ := d.reduce s
    exact ⟨⟨(a,b,c),h⟩,t⟩
  choose tag z nz eq using rep
  refine ⟨⟨tag,?_⟩⟩
  intro s t h
  apply d.separates s t (z t) (z s) (nz t) (nz s)
  rw [eq s,eq t,h]
  ring

def certificate (d : CoveringData) : SmallDescent 2 := by
  let tag := Classical.choice (tagExists d)
  letI := d.groupS
  letI : Finite Label := Nat.finite_of_card_ne_zero (by rw [labelCount]; decide)
  letI : Finite d.S := Finite.of_injective tag tag.injective
  have b := Nat.card_le_card_of_injective tag tag.injective
  rw [labelCount] at b
  exact ⟨d.S,d.δ,d.π,d.kernel,d.exactAtS,d.lifts,by omega⟩

theorem oddSha (d : CoveringData) : ¬ 2 ∣ shaOrder :=
  excludePrime Nat.prime_two (certificate d)

theorem combined (d : CoveringData) {L : ℂ → ℂ}
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hd : Differentiable ℂ L)
    {a b : ℕ} (hb : 0 < b) (rat : normalized L * b = a)
    (two : -1 ≤ discrepancy a b shaOrder 2)
    (odd : ∀ p : ℕ, p.Prime → p ≠ 2 → 0 ≤ discrepancy a b shaOrder p) :
    shaOrder = 1 ∧ lead L =
      ((neronPeriod * regulator * shaOrder * T / (torsionOrder:ℝ)^2 : ℝ):ℂ) :=
  halfComparison hc hd (oddSha d) hb rat two odd

#print axioms embeddedTest
#print axioms oddSha
#print axioms combined
end
end FVLT.Curve37.Two
