import KummerLift37
namespace FVLT.Curve37.Lift
noncomputable section
open OAI.NumberTheory.ShaCohomology ContinuousCohomology TopRep
open WeierstrassCurve
set_option maxHeartbeats 2000000

def fixedPoints : AddSubgroup X where
  carrier := {P | ∀ g : G, X.ρ g P = P}
  zero_mem' _g := map_zero _
  add_mem' {a b} ha hb g := (map_add _ a b).trans (congrArg₂ (· + ·) (ha g) (hb g))
  neg_mem' {a} ha g := (map_neg _ a).trans (congrArg Neg.neg (ha g))

def gauge : AddSubgroup pairs where
  carrier := {w | ∃ R : X, w.val.2 = R + R ∧ ∀ g, eval w.val.1 g = boundary R g}
  zero_mem' := by
    refine ⟨0,(zero_add _).symm,fun g => ?_⟩
    change eval (0 : Z) g = boundary 0 g
    simp [evalZero,boundary]
  add_mem' := by
    rintro u v ⟨P,h,hP⟩ ⟨Q,k,hQ⟩
    refine ⟨P+Q, ?_, fun g => ?_⟩
    · change u.val.2 + v.val.2 = _
      rw [h,k,add_add_add_comm]
    · change eval (u.val.1+v.val.1) g = _
      rw [evalAdd,hP,hQ]
      unfold boundary
      rw [map_add]
      abel
  neg_mem' := by
    rintro u ⟨P,h,hP⟩
    refine ⟨-P,?_,fun g => ?_⟩
    · change -u.val.2 = _
      rw [h,neg_add]
    · change eval (-u.val.1) g = _
      rw [evalNeg,hP]
      unfold boundary
      rw [map_neg]
      abel

abbrev Descent := pairs ⧸ gauge

def forget : Descent →+ Sha := QuotientAddGroup.lift gauge projection (by
  rintro u ⟨P,_,hP⟩
  apply AddMonoidHom.mem_ker.mpr
  exact Subtype.ext ((zero_iff _).2 ⟨P,hP⟩))

theorem forgetRange (x : Sha) : x ∈ forget.range ↔ (2:ℕ) • x = 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective gauge u
    exact killed w
  · intro h
    obtain ⟨w,rfl⟩ := lifts x h
    exact ⟨QuotientAddGroup.mk' gauge w,rfl⟩

def fixedPair : fixedPoints →+ pairs where
  toFun Q := ⟨(0,Q.val),by
    constructor
    · change (π X 1).hom 0 ∈ _
      rw [map_zero]
      exact E.tateShafarevich.zero_mem
    · intro g
      change eval (0 : Z) g + eval 0 g = boundary Q.val g
      simp [evalZero,boundary,Q.property g]⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext (zero_add _).symm rfl)

def injectFixed := (QuotientAddGroup.mk' gauge).comp fixedPair

theorem fixedKernel (Q : fixedPoints) :
    injectFixed Q = 0 ↔ ∃ R : fixedPoints, Q = (2:ℕ) • R := by
  change QuotientAddGroup.mk (fixedPair Q) = (0 : Descent) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨R,h,hR⟩
    have hf : R ∈ fixedPoints := by
      intro g
      exact sub_eq_zero.mp ((hR g).symm.trans (evalZero g))
    exact ⟨⟨R,hf⟩, by rw [two_smul]; exact Subtype.ext h⟩
  · rintro ⟨R,rfl⟩
    rw [two_smul]
    refine ⟨R.val,rfl,fun g => ?_⟩
    change eval (0 : Z) g = boundary R.val g
    simp [evalZero,boundary,R.property g]

theorem exactFixed : forget.ker = injectFixed.range := by
  ext u
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective gauge u
  constructor
  · intro hw
    have hz : (π X 1).hom w.val.1 = 0 :=
      congrArg Subtype.val (AddMonoidHom.mem_ker.mp hw)
    obtain ⟨P,hP⟩ := (zero_iff _).mp hz
    let Q := w.val.2 - (P+P)
    have hf : Q ∈ fixedPoints := by
      intro g
      have ht := w.property.2 g
      rw [hP] at ht
      unfold boundary at ht
      unfold Q
      rw [map_sub,map_add]
      have hx := eq_add_of_sub_eq ht.symm
      rw [hx]
      abel
    let q : fixedPoints := ⟨Q,hf⟩
    refine ⟨q,Eq.symm ?_⟩
    change (QuotientAddGroup.mk' gauge) w = (QuotientAddGroup.mk' gauge) (fixedPair q)
    rw [← sub_eq_zero,← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨P,?_,fun g => ?_⟩
    · change w.val.2 - (w.val.2 - (P+P)) = _
      abel
    · change eval (w.val.1 - 0) g = _
      rw [sub_zero]; exact hP g
  · rintro ⟨q,h⟩
    rw [← h]
    apply AddMonoidHom.mem_ker.mpr
    exact Subtype.ext (map_zero (π X 1).hom)

#print axioms forgetRange
#print axioms fixedKernel
#print axioms exactFixed
end
end FVLT.Curve37.Lift

