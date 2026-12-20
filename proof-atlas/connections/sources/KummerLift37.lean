import ShaDescent37
namespace FVLT.Curve37.Lift
noncomputable section
open OAI.NumberTheory.ShaCohomology ContinuousCohomology TopRep
open WeierstrassCurve
set_option maxHeartbeats 1800000

abbrev X := E.galoisRepresentation
abbrev Z := cocycles X 1
abbrev G := Field.absoluteGaloisGroup ℚ

def boundary (P : X) (g : G) : X := X.ρ g P - P

lemma evalAdd (x y : Z) (g : G) : eval (x+y) g = eval x g + eval y g := by
  unfold eval cochain
  rw [map_add]
  rfl

lemma evalZero (g : G) : eval (0 : Z) g = 0 := by
  unfold eval cochain
  rw [map_zero]
  rfl

lemma evalNeg (x : Z) (g : G) : eval (-x) g = -eval x g := by
  unfold eval cochain
  rw [map_neg]
  rfl

def pairs : AddSubgroup (Z × X) where
  carrier := {w | (π X 1).hom w.1 ∈ E.tateShafarevich ∧
    ∀ g, eval w.1 g + eval w.1 g = boundary w.2 g}
  zero_mem' := by
    change (π X 1).hom 0 ∈ _ ∧ ∀ g, eval (0 : Z) g + eval (0 : Z) g = boundary 0 g
    simp [evalZero,boundary]
  add_mem' := by
    intro u v hu hv
    constructor
    · rw [Prod.fst_add,map_add]
      exact E.tateShafarevich.add_mem hu.1 hv.1
    intro g
    rw [Prod.fst_add,Prod.snd_add,evalAdd,add_add_add_comm,hu.2,hv.2]
    unfold boundary
    rw [map_add]
    abel
  neg_mem' := by
    intro u hu
    constructor
    · rw [Prod.fst_neg,map_neg]
      exact E.tateShafarevich.neg_mem hu.1
    intro g
    rw [Prod.fst_neg,Prod.snd_neg,evalNeg,← neg_add,hu.2]
    unfold boundary
    rw [map_neg]
    abel

def projection : pairs →+ Sha where
  toFun w := ⟨(π X 1).hom w.val.1,w.property.1⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem lifts (x : Sha) (h : (2:ℕ) • x = 0) : x ∈ projection.range := by
  have h2 : (π X 1).hom (rep x.val + rep x.val) = 0 := by
    rw [map_add, pi_rep]
    rw [two_smul] at h
    exact congrArg Subtype.val h
  obtain ⟨P,hP⟩ := (zero_iff _).1 h2
  refine ⟨⟨(rep x.val,P),?_,?_⟩,Subtype.ext (pi_rep x.val)⟩
  · change (π X 1).hom (rep x.val) ∈ _
    rw [pi_rep]
    exact x.property
  · intro g
    exact (evalAdd _ _ g).symm.trans (hP g)

theorem killed (w : pairs) : (2:ℕ) • projection w = 0 := by
  rw [two_smul]
  apply Subtype.ext
  change (π X 1).hom w.val.1 + (π X 1).hom w.val.1 = 0
  rw [← map_add]
  exact (zero_iff _).2 ⟨w.val.2, fun g => (evalAdd _ _ g).trans (w.property.2 g)⟩

#print axioms lifts
#print axioms killed
end
end FVLT.Curve37.Lift

