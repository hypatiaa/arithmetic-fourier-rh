import Box37
namespace FVLT.Curve37
open WeierstrassCurve Affine.Point
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
theorem pt1 : E.Nonsingular (0) (0) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult1 : (1:ℕ) • P = .some _ _ pt1 := by
  rw [one_smul]; rfl

theorem pt2 : E.Nonsingular (1) (0) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult2 : (2:ℕ) • P = .some _ _ pt2 := by
  rw [show (2:ℕ) = 1+1 by decide,add_smul,mult1]
  rw [add_some (by norm_num [Affine.negY,E]),Affine.Point.some.injEq]
  norm_num [Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope,E]

theorem pt3 : E.Nonsingular (-1) (-1) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult3 : (3:ℕ) • P = .some _ _ pt3 := by
  rw [show (3:ℕ) = 2+1 by decide,add_smul,mult2,mult1]
  rw [add_some (by norm_num [Affine.negY,E]),Affine.Point.some.injEq]
  norm_num [Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope,E]

theorem pt4 : E.Nonsingular (2) (-3) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult4 : (4:ℕ) • P = .some _ _ pt4 := by
  rw [show (4:ℕ) = 2+2 by decide,add_smul,mult2]
  rw [add_some (by norm_num [Affine.negY,E]),Affine.Point.some.injEq]
  norm_num [Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope,E]

theorem pt5 : E.Nonsingular (1/4) (-5/8) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult5 : (5:ℕ) • P = .some _ _ pt5 := by
  rw [show (5:ℕ) = 4+1 by decide,add_smul,mult4,mult1]
  rw [add_some (by norm_num [Affine.negY,E]),Affine.Point.some.injEq]
  norm_num [Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope,E]

theorem pt6 : E.Nonsingular (6) (14) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult6 : (6:ℕ) • P = .some _ _ pt6 := by
  rw [show (6:ℕ) = 3+3 by decide,add_smul,mult3]
  rw [add_some (by norm_num [Affine.negY,E]),Affine.Point.some.injEq]
  norm_num [Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope,E]

theorem pt8 : E.Nonsingular (21/25) (-69/125) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult8 : (8:ℕ) • P = .some _ _ pt8 := by
  rw [show (8:ℕ) = 4+4 by decide,add_smul,mult4]
  rw [add_some (by norm_num [Affine.negY,E]),Affine.Point.some.injEq]
  norm_num [Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope,E]

theorem pt16 : E.Nonsingular (480106/4225) (332513754/274625) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult16 : (16:ℕ) • P = .some _ _ pt16 := by
  rw [show (16:ℕ) = 8+8 by decide,add_smul,mult8]
  rw [add_some (by norm_num [Affine.negY,E]),Affine.Point.some.injEq]
  norm_num [Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope,E]

theorem pt32 : E.Nonsingular (53139223644814624290821/1870098771536627436025) (12201668323950325956888219182513256/80871745605559864852893980186125) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult32 : (32:ℕ) • P = .some _ _ pt32 := by
  rw [show (32:ℕ) = 16+16 by decide,add_smul,mult16]
  rw [add_some (by norm_num [Affine.negY,E]),Affine.Point.some.injEq]
  norm_num [Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope,E]

theorem pt64 : E.Nonsingular (7992785214525214310761922211096702077888411640071121163363316782813041301331174084978415306/1121080192639107892511484912658843897619639665241626463680998832525324983787551695058628225) (21787797941888441832748359551159410418935357795840472165542929718658846553047185761290868495932650148878050158092788627131364627996116421/1187011753396780525140591377790268866068426709795832931293373730880714916882976288742190314545472841296831071485573766533101698206514625) :=
  E.equation_iff_nonsingular.mp ((equation _ _).mpr (by norm_num))
theorem mult64 : (64:ℕ) • P = .some _ _ pt64 := by
  rw [show (64:ℕ) = 32+32 by decide,add_smul,mult32]
  rw [add_some (by norm_num [Affine.negY,E]),Affine.Point.some.injEq]
  norm_num [Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope,E]

theorem smallMult {x y : ℚ} (h : E.Nonsingular x y)
    (ha : x.num.natAbs < 8) (hd : x.den < 8) :
    ∃ n : ℕ, 1 ≤ n ∧ (Affine.Point.some x y h = n • P ∨ Affine.Point.some x y h = -(n • P)) := by
  rcases box ((equation _ _).mp h.1) ha hd with e|e|e|e|e|e
  · refine ⟨3,by decide,?_⟩
    rw [mult3]
    exact X_eq_iff.mp e
  · refine ⟨1,by decide,?_⟩
    rw [mult1]
    exact X_eq_iff.mp e
  · refine ⟨2,by decide,?_⟩
    rw [mult2]
    exact X_eq_iff.mp e
  · refine ⟨4,by decide,?_⟩
    rw [mult4]
    exact X_eq_iff.mp e
  · refine ⟨6,by decide,?_⟩
    rw [mult6]
    exact X_eq_iff.mp e
  · refine ⟨5,by decide,?_⟩
    rw [mult5]
    exact X_eq_iff.mp e
#print axioms mult64
#print axioms smallMult
end FVLT.Curve37
