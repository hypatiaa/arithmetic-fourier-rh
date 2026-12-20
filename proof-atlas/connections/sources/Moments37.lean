import Sign37
namespace FVLT.Curve37
open Real MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1800000
def Matches (F : ℝ → ℂ) : Prop :=
  ∀ t > 1, HasSum (fun i : ℕ => (↑(a37 (i+1)*kernel (c37*(↑(i+1:ℕ))) t) : ℂ)) (F t)

theorem cp : 0 < c37 := by linarith [scale]

theorem exchange {F : ℝ → ℂ} (hF : Matches F)
    (W : ℝ → ℝ) (T : ℕ → ℝ) (hs : Summable T)
    (pos : ∀ x > 1, 0 ≤ W x)
    (hi : ∀ i : ℕ, IntegrableOn (fun t => W t * kernel (c37*(↑(i+1:ℕ))) t) (Ioi 1))
    (eq : ∀ i : ℕ, a37 (i+1) * (∫ t in Ioi (1:ℝ), W t * kernel (c37*(↑(i+1:ℕ))) t) = T i) :
    (∫ t in Ioi (1:ℝ), W t • F t) = ((∑' i, T i : ℝ):ℂ) := by
  let G (i : ℕ) (t : ℝ) := a37 (i+1) * (W t * kernel (c37*(↑(i+1:ℕ))) t)
  have hG (i : ℕ) : IntegrableOn (G i) (Ioi 1) := (hi i).const_mul _
  have s : Summable (fun i => ∫ t in Ioi (1:ℝ), ‖G i t‖) := by
    apply hs.abs.congr
    intro i
    rw [← eq i,abs_mul]
    have nn (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : 0 ≤ W t * kernel (c37*(↑(i+1:ℕ))) t :=
      mul_nonneg (pos _ ht) (exp_pos _).le
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi nn),← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [G,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos _ ht),
      abs_of_nonneg (show 0 ≤ kernel (c37*(↑(i+1:ℕ))) t from (exp_pos _).le)]
  have e (i : ℕ) : T i = ∫ t in Ioi (1:ℝ), G i t := by
    unfold G; rw [integral_const_mul,eq]
  simp_rw [e]
  rw [integral_tsum_of_summable_integral_norm hG s,← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have j := (hF t ht).const_smul (W t)
  have y : HasSum (fun i => (↑(G i t) : ℂ)) (W t • F t) := by
    apply j.congr_fun
    intro i
    simp [G,Complex.real_smul,mul_left_comm]
  simpa only [Complex.ofReal_tsum] using y.tsum_eq.symm

theorem moments {F : ℝ → ℂ} (hF : Matches F) :
    (∫ t in Ioi (1:ℝ), F t) = ↑(mass37/c37) ∧
    (∫ t in Ioi (1:ℝ), log t • F t) = ↑(D37/(2*c37)) := by
  have h := cp
  constructor
  · have z := exchange hF (fun _ => 1) (fun i => plainTerm (i+1)/c37)
      (massPositive.1.div_const _) (fun _ _ => zero_le_one)
      (fun i => by simp only [one_mul]; exact (expInt (by positivity)).1)
      (fun i => by
        simp only [one_mul,plainTerm]
        rw [(expInt (by positivity : 0 < c37*(↑(i+1:ℕ)))).2,
          ← neg_mul,mul_comm (-c37),exp_nat_mul]
        field_simp)
    simpa only [one_smul,tsum_div_const,mass37] using z
  · have z := exchange hF log (fun i => term a37 (i+1)/(2*c37))
      (interval37.1.div_const _) (fun _ ht => log_nonneg ht.le)
      (fun i => (logInt (by positivity)).1)
      (fun i => by
        change a37 (i+1) * (∫ t in Ioi (1:ℝ), logKernel (c37*(↑(i+1:ℕ))) t) = _
        rw [(logInt (by positivity : 0 < c37*(↑(i+1:ℕ)))).2,term]
        field_simp)
    simpa only [tsum_div_const,D37] using z

#print axioms moments
end
end FVLT.Curve37
