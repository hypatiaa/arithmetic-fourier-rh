import RealPlaces37
import LocalBranch37
namespace FVLT.Curve37.Two
open NumberField IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1800000

/-- Local square-class conditions in an individual completion. The
infinity, affine and derivative cases use the same representative A. -/
def AtPrime (A : K37) (v : HeightOneSpectrum (𝓞 K37)) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ ι : ℚ_[p] →+* v.adicCompletion K37,
    (∀ x y, ‖ι x‖ ≤ ‖ι y‖ ↔ ‖x‖ ≤ ‖y‖) ∧
    ∃ b : v.adicCompletion K37,
      FinitePlace.embedding v A = b^2 ∨
      (∃ x y : ℚ_[p], y^2+y=x^3-x ∧ FinitePlace.embedding v A =
        (ι x - FinitePlace.embedding v r37)*b^2) ∨
      (∃ x : ℚ_[p], 4*x^3-4*x+1=0 ∧ ι x = FinitePlace.embedding v r37 ∧
        FinitePlace.embedding v A = ι (3*x^2-1)*b^2)

def FiniteAdmissible (A : K37) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K37), ∃ p : ℕ, ∃ hp : Fact p.Prime, @AtPrime A v p hp

theorem finiteEven (A : K37) (h : FiniteAdmissible A) : EvenPlaces A := by
  intro v
  obtain ⟨p,hp,ι,compat,b,hb⟩ := h v
  rcases hb with e|e|⟨x,hx,_,e⟩
  · exact Local.placeSquare v A r37 root37 ι compat ⟨b,Or.inl e⟩
  · exact Local.placeSquare v A r37 root37 ι compat ⟨b,Or.inr e⟩
  · exact Local.placeBranch v A ι compat x hx b e

theorem localToTwo (A : K37) (ha : A ≠ 0) (hf : FiniteAdmissible A)
    (hr : RealAdmissible A) :
    ∃ c : Bool, ∃ z : K37, z ≠ 0 ∧ A = value (label c)*z^2 :=
  branchLabels A ha (finiteEven A hf) hr

/-- Local square-class data in the cubic field is already rationally represented. -/
theorem rationalRepresentative (A : K37) (ha : A ≠ 0) (hf : FiniteAdmissible A)
    (hr : RealAdmissible A) :
    ∃ Q : E.Point, ∃ z : K37, z ≠ 0 ∧ A = classValue r37 Q * z^2 := by
  obtain ⟨c,z,hz,h⟩ := localToTwo A ha hf hr
  obtain ⟨Q,u,hu,e⟩ := rationalLabels (label c)
  refine ⟨Q,z/u,div_ne_zero hz hu,?_⟩
  rw [e,h,div_pow]
  field_simp

/-- Remaining comparison. Detection only against rational images suffices.
No cardinality bound on the descent group is assumed. -/
structure CubicComparison where
  f : Lift.Descent → K37
  nonzero : ∀ s, f s ≠ 0
  finite : ∀ s, FiniteAdmissible (f s)
  real : ∀ s, RealAdmissible (f s)
  detects : ∀ s (Q : E.Point) (z : K37), z ≠ 0 →
    f s = classValue r37 Q * z^2 → s = Lift.delta Q

theorem allRational (d : CubicComparison) : Function.Surjective Lift.delta := by
  intro s
  obtain ⟨Q,z,hz,h⟩ := rationalRepresentative (d.f s) (d.nonzero s) (d.finite s) (d.real s)
  exact ⟨Q,(d.detects s Q z hz h).symm⟩

theorem shaTwoZeroIff : (∀ x : Sha, (2:ℕ) • x = 0 → x = 0) ↔
    Function.Surjective Lift.delta := by
  constructor
  · intro h s
    change s ∈ Lift.delta.range
    rw [← Lift.exactAtDescent, AddMonoidHom.mem_ker]
    exact h _ ((Lift.forgetRange _).mp ⟨s,rfl⟩)
  · intro h x hx
    obtain ⟨s,rfl⟩ := (Lift.forgetRange x).mpr hx
    rw [← AddMonoidHom.mem_ker,Lift.exactAtDescent]
    exact h s

theorem zeroFromComparison (d : CubicComparison) (x : Sha) (hx : (2:ℕ) • x = 0) : x = 0 :=
  shaTwoZeroIff.mpr (allRational d) x hx

theorem oddFromComparison (d : CubicComparison) : ¬ 2 ∣ shaOrder := by
  intro h
  obtain ⟨x,hn,hx⟩ := (shaPrimeDivisor Nat.prime_two).mp h
  exact hn (zeroFromComparison d x hx)

#print axioms localToTwo
#print axioms rationalRepresentative
#print axioms zeroFromComparison
end
end FVLT.Curve37.Two
