import KummerLift37Quot
import Mathlib.FieldTheory.Galois.Infinite
namespace FVLT.Curve37.Lift
noncomputable section
open WeierstrassCurve Affine
open scoped Classical
set_option maxHeartbeats 2000000
abbrev C := AlgebraicClosure ℚ

def rational : E.Point →+ fixedPoints :=
  (Point.baseChange (W' := E) ℚ C).codRestrict fixedPoints (by
    intro Q g
    exact Point.map_baseChange g.toAlgHom Q)

theorem rational_inj : Function.Injective rational := by
  intro Q R h
  exact Point.map_injective (W' := E) (Algebra.ofId ℚ C) (congrArg Subtype.val h)

theorem rational_surj : Function.Surjective rational := by
  rintro ⟨Q,hQ⟩
  change (E.baseChange C).Point at Q
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    have hg (g : Gal(C/ℚ)) : g x = x ∧ g y = y := by
      exact Point.some.inj (hQ g)
    obtain ⟨a,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr (fun g => (hg g).1)
    obtain ⟨b,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) y).mpr (fun g => (hg g).2)
    have hn := (E.baseChange_nonsingular (Algebra.ofId ℚ C).injective a b).mp h
    exact ⟨.some a b hn,rfl⟩

def delta : E.Point →+ Descent := injectFixed.comp rational

theorem kernel (Q : E.Point) : delta Q = 0 ↔ ∃ R, Q = (2:ℕ) • R := by
  rw [delta,AddMonoidHom.comp_apply,fixedKernel]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨R,rfl⟩ := rational_surj q
    exact ⟨R,rational_inj (hq.trans (map_nsmul rational _ _).symm)⟩
  · rintro ⟨R,rfl⟩
    exact ⟨rational R,map_nsmul rational _ _⟩

theorem exactAtDescent : forget.ker = delta.range := by
  rw [exactFixed]
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨R,rfl⟩ := rational_surj q
    exact ⟨R,rfl⟩
  · rintro ⟨R,rfl⟩
    exact ⟨rational R,rfl⟩

#print axioms kernel
#print axioms exactAtDescent
end
end FVLT.Curve37.Lift

