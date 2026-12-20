import VerifiedMellin37
namespace FVLT.Curve37
open MeasureTheory Real Set Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
def gk (a b x : ℝ) := (√((x^2+a^2)*(x^2+b^2)))⁻¹
def J (a b : ℝ) := ∫ x in Ioi (0:ℝ), gk a b x

theorem diagonal (a : ℝ) (ha : 0 < a) :
    Integrable (gk a a) ∧ J a a = π/(2*a) := by
  have e : gk a a = fun x => a⁻¹ * (a⁻¹ * (1+(a⁻¹*x)^2)⁻¹) := by
    ext x
    unfold gk
    rw [← sq,Real.sqrt_sq (by positivity)]
    field_simp
    ring
  unfold J
  rw [e]
  constructor
  · have u := (integrable_inv_one_add_sq.comp_div ha.ne').const_mul a⁻¹
    simpa only [div_eq_inv_mul] using u.const_mul a⁻¹
  · rw [integral_const_mul,integral_const_mul,
      integral_comp_mul_left_Ioi (fun x => (1+x^2)⁻¹) 0 (inv_pos.mpr ha),
      mul_zero,integral_Ioi_inv_one_add_sq,smul_eq_mul,arctan_zero]
    field_simp
    ring

theorem gkAnti {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hbd : b ≤ d) (x : ℝ) :
    gk c d x ≤ gk a b x := by
  unfold gk
  gcongr

theorem integrableG {a b : ℝ} (ha : 0<a) (hb : 0<b) : Integrable (gk a b) := by
  have hm := lt_min ha hb
  apply (diagonal _ hm).1.mono_nonneg
  · apply Continuous.aestronglyMeasurable
    unfold gk; fun_prop (disch:=intro x; positivity)
  · exact Filter.Eventually.of_forall fun x => by unfold gk; positivity
  · exact Filter.Eventually.of_forall (gkAnti hm hm (min_le_left _ _) (min_le_right _ _))

theorem sandwich {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    π/(2*b) ≤ J a b ∧ J a b ≤ π/(2*a) := by
  have hb := ha.trans_le hab
  rw [← (diagonal b hb).2,← (diagonal a ha).2]
  have i := (integrableG ha hb).integrableOn (s:=Ioi (0:ℝ))
  exact ⟨setIntegral_mono_on (diagonal b hb).1.integrableOn i measurableSet_Ioi
    (fun x _ => gkAnti ha hb hab le_rfl x),
    setIntegral_mono_on i (diagonal a ha).1.integrableOn measurableSet_Ioi
    (fun x _ => gkAnti ha ha le_rfl hab x)⟩

theorem evenIntegral {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x : ℝ, gk a b x) = 2 * J a b := by
  have e : (fun x => gk a b (-x)) = gk a b := by ext; simp [gk]
  have t := integral_comp_neg_Iic 0 (gk a b)
  rw [neg_zero,e] at t
  rw [← integral_add_compl measurableSet_Iic (integrableG ha hb) (s:=Iic (0:ℝ)),
    compl_Iic,t,two_mul,J]
#print axioms sandwich
#print axioms evenIntegral
end
end FVLT.Curve37
