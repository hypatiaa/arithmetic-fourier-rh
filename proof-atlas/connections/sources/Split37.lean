import Central37
namespace FVLT.Curve37
open Real MeasureTheory Set Filter Topology
noncomputable section

theorem foldAtOne (F : ℝ → ℂ) (w : ℂ) (hi : IntegrableOn F (Ioi 0))
    (inv : ∀ x > 0, F x⁻¹ = w * (x:ℂ)^2 * F x) :
    (∫ t in Ioi (0:ℝ), F t) = (1+w) * ∫ t in Ioi (1:ℝ), F t := by
  have h := integral_comp_rpow_Ioi ((Ioc (0:ℝ) 1).indicator F) (by norm_num : (-1:ℝ) ≠ 0)
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (fun _ ht => ht.1)] at h
  have j : (∫ t in Ioc (0:ℝ) 1, F t) = w * ∫ t in Ioi (1:ℝ), F t := by
    rw [← h,← integral_Ici_eq_integral_Ioi (x:=(1:ℝ)),← integral_const_mul]
    have u : Ioi (0:ℝ) ∩ Ici 1 = Ici 1 := inter_eq_right.mpr (fun t ht => lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (show 1 ≤ t from ht))
    rw [← u,← setIntegral_indicator measurableSet_Ici]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    dsimp only
    rw [Real.rpow_neg_one,show (-1:ℝ)-1 = -2 by norm_num,Real.rpow_neg hx.le,Real.rpow_two,
        abs_neg,abs_one,one_mul]
    by_cases hx1 : 1 ≤ x
    · rw [indicator_of_mem (show x⁻¹ ∈ Ioc (0:ℝ) 1 from ⟨inv_pos.mpr hx,inv_le_one_of_one_le₀ hx1⟩),
        indicator_of_mem (show x ∈ Ici (1:ℝ) from hx1),inv x hx,Complex.real_smul]
      push_cast
      have hne : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      field_simp
    · rw [indicator_of_notMem (show x⁻¹ ∉ Ioc (0:ℝ) 1 from fun h => hx1 ((inv_le_one₀ hx).mp h.2)),
        indicator_of_notMem (show x ∉ Ici (1:ℝ) from hx1),smul_zero]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), setIntegral_union (s:=Ioc (0:ℝ) 1) (t:=Ioi 1)
    (disjoint_left.mpr (fun x hx hy => (not_lt.mpr hx.2) hy)) measurableSet_Ioi
    (hi.mono_set (fun _ ht => ht.1)) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),j]
  ring

theorem foldLog (F : ℝ → ℂ) (w : ℂ)
    (hi : IntegrableOn (fun t => log t • F t) (Ioi 0))
    (inv : ∀ x > 0, F x⁻¹ = w * (x:ℂ)^2 * F x) :
    (∫ t in Ioi (0:ℝ), log t • F t) = (1-w) * ∫ t in Ioi (1:ℝ), log t • F t := by
  rw [sub_eq_add_neg]
  apply foldAtOne _ _ hi
  intro x hx
  rw [Real.log_inv,inv x hx,Complex.real_smul,Complex.real_smul]
  push_cast
  ring
#print axioms foldLog
end
end FVLT.Curve37
