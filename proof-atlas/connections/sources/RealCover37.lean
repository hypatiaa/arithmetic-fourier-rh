import Cover37
namespace FVLT.Curve37.Two
noncomputable section

/-- Real square equations away from the three branch values. -/
def realLift (a b c : Bool) : Prop :=
  ∃ x : ℝ, 0 < cubic x ∧
    ∀ r : ℝ, cubic r = 0 → ∃ z : ℝ, x-r = unitRep a b c r * z^2

theorem realSquareTest (a b c : Bool) : realLift a b c ↔ realAllowed a b c := by
  constructor
  · rintro ⟨x,h,f⟩
    obtain ⟨l,hl⟩ := f low rootSpec.1
    obtain ⟨m,hm⟩ := f mid rootSpec.2.1
    obtain ⟨u,hu⟩ := f high rootSpec.2.2.1
    have t : 0 < x-low ∧ 0 < (x-mid)*(x-high) := by
      rcases (positiveLocus x).mp h with e|e
      · exact ⟨sub_pos.mpr e.1,mul_pos_of_neg_of_neg (sub_neg.mpr e.2)
          (sub_neg.mpr (e.2.trans mh37))⟩
      · have hh : high < x := e
        exact ⟨sub_pos.mpr (lh37.trans hh),mul_pos (sub_pos.mpr (mh37.trans hh))
          (sub_pos.mpr hh)⟩
    have p : 0 < unitRep a b c low * l^2 := hl ▸ t.1
    have q : 0 < (unitRep a b c mid * unitRep a b c high) * (m*u)^2 := by
      convert t.2 using 1
      rw [hm,hu]
      ring
    exact ⟨pos_of_mul_pos_left p (sq_nonneg _),pos_of_mul_pos_left q (sq_nonneg _)⟩
  · intro ha
    obtain ⟨rfl,rfl⟩ := (filterUnits a b c).mp ha
    cases c
    · refine ⟨1,by norm_num [cubic],?_⟩
      intro r hr
      have h : high < 1 := by
        have v : high ∈ Set.Ioo ((4:ℝ)/5) (9/10) := roots.2.2.choose_spec.1
        linarith [v.2]
      have le : r ≤ 1 := by
        rw [cubicFactors] at hr
        by_contra! k
        exact (show 0 < 4*(r-low)*(r-mid)*(r-high) by
          have := sub_pos.mpr (lh37.trans (h.trans k))
          have := sub_pos.mpr (mh37.trans (h.trans k))
          have := sub_pos.mpr (h.trans k)
          positivity).ne hr.symm
      exact ⟨Real.sqrt (1-r),by simp [unitRep,Real.sq_sqrt (sub_nonneg.mpr le)]⟩
    · refine ⟨0,by norm_num [cubic],?_⟩
      intro r hr
      exact ⟨2*r^2+2*r-1,by simpa [unitRep] using oddUnit r hr⟩

theorem realLiftExactly (a b c : Bool) : realLift a b c ↔ a = false ∧ b = false :=
  (realSquareTest a b c).trans (filterUnits a b c)

#print axioms realLiftExactly
end
end FVLT.Curve37.Two
