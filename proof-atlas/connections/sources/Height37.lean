import Formula37

namespace FVLT.Curve37

theorem divisor {a d k : ℤ} (cop : IsCoprime a d)
    (hf : k ∣ (dbl (a,d)).1) (hg : k ∣ (dbl (a,d)).2) : k ∣ 37 := by
  obtain ⟨e1,e2⟩ := bezout a d
  have hd : k ∣ 37*d^7 := by
    rw [← e1]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)
  have ha : k ∣ 37*a^7 := by
    rw [← e2]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)
  obtain ⟨x,y,h⟩ := (show IsCoprime (a^7) (d^7) from cop.pow)
  have hv : (37:ℤ) = x*(37*a^7) + y*(37*d^7) := by
    linear_combination -37*h
  rw [hv]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hd _)

private theorem aux {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x+y| ≤ A+B := (abs_add_le _ _).trans (add_le_add hx hy)

theorem heightPoly {a d f g M N : ℝ} (ha : |a| ≤ M) (hd : |d| ≤ M)
    (hm : |a| = M ∨ |d| = M) (pos : 0 < M)
    (hf : |f| ≤ 37*N) (hg : |g| ≤ 37*N)
    (e1 : (-48*a^2*d+64*d^3)*f+(12*a^3+20*a*d^2-27*d^3)*g = 37*d^7)
    (e2 : (37*a^3+4*a^2*d-26*a*d^2+6*d^3)*f+(-a^3-12*a^2*d+14*a*d^2-6*d^3)*g = 37*a^7) :
    M^4 ≤ 171*N := by
  have hn : 0 ≤ N := by linarith [abs_nonneg f]
  have d1 : |(-48*a^2*d+64*d^3)| ≤ 112*M^3 := by
    have t : |-48*a^2*d| ≤ 48*M^2*M := by
      rw [abs_mul,abs_mul,abs_pow]; simp only [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<48)]; gcongr
    have u : |64*d^3| ≤ 64*M^3 := by rw [abs_mul,abs_pow]; norm_num; gcongr
    exact (aux t u).trans_eq (by ring)
  have d2 : |12*a^3+20*a*d^2-27*d^3| ≤ 59*M^3 := by
    rw [sub_eq_add_neg]
    have t : |12*a^3| ≤ 12*M^3 := by rw [abs_mul,abs_pow]; norm_num; gcongr
    have u : |20*a*d^2| ≤ 20*M*M^2 := by rw [abs_mul,abs_mul,abs_pow]; simp only [abs_of_pos (by norm_num : (0:ℝ)<20)]; gcongr
    have v : |-(27*d^3)| ≤ 27*M^3 := by rw [abs_neg,abs_mul,abs_pow]; norm_num; gcongr
    exact (aux (aux t u) v).trans_eq (by ring)
  have a1 : |37*a^3+4*a^2*d-26*a*d^2+6*d^3| ≤ 73*M^3 := by
    rw [sub_eq_add_neg]
    have t : |37*a^3| ≤ 37*M^3 := by rw [abs_mul,abs_pow]; norm_num; gcongr
    have u : |4*a^2*d| ≤ 4*M^2*M := by rw [abs_mul,abs_mul,abs_pow]; simp only [abs_of_pos (by norm_num : (0:ℝ)<4)]; gcongr
    have v : |-(26*a*d^2)| ≤ 26*M*M^2 := by rw [abs_neg,abs_mul,abs_mul,abs_pow]; simp only [abs_of_pos (by norm_num : (0:ℝ)<26)]; gcongr
    have w : |6*d^3| ≤ 6*M^3 := by rw [abs_mul,abs_pow]; norm_num; gcongr
    exact (aux (aux (aux t u) v) w).trans_eq (by ring)
  have a2 : |-a^3-12*a^2*d+14*a*d^2-6*d^3| ≤ 33*M^3 := by
    simp only [sub_eq_add_neg]
    have t : |-a^3| ≤ M^3 := by rw [abs_neg,abs_pow]; gcongr
    have u : |-(12*a^2*d)| ≤ 12*M^2*M := by rw [abs_neg,abs_mul,abs_mul,abs_pow]; simp only [abs_of_pos (by norm_num : (0:ℝ)<12)]; gcongr
    have v : |14*a*d^2| ≤ 14*M*M^2 := by rw [abs_mul,abs_mul,abs_pow]; simp only [abs_of_pos (by norm_num : (0:ℝ)<14)]; gcongr
    have w : |-(6*d^3)| ≤ 6*M^3 := by rw [abs_neg,abs_mul,abs_pow]; norm_num; gcongr
    exact (aux (aux (aux t u) v) w).trans_eq (by ring)
  have combine (x y A B : ℝ) (hx : |x| ≤ A) (hy : |y| ≤ B) :
      |x*f+y*g| ≤ A*(37*N)+B*(37*N) := by
    apply aux
    · rw [abs_mul]; exact mul_le_mul hx hf (abs_nonneg _) ((abs_nonneg _).trans hx)
    · rw [abs_mul]; exact mul_le_mul hy hg (abs_nonneg _) ((abs_nonneg _).trans hy)
  apply le_of_mul_le_mul_left _ (show 0 < 37*M^3 by positivity)
  rcases hm with h|h
  · have he := combine _ _ _ _ a1 a2
    rw [e2,abs_mul,abs_pow,h,abs_of_pos (by norm_num : (0:ℝ)<37)] at he
    linarith [show 0 ≤ M^3*N by positivity]
  · have he := combine _ _ _ _ d1 d2
    rw [e1,abs_mul,abs_pow,h,abs_of_pos (by norm_num : (0:ℝ)<37)] at he
    linarith

theorem drift {M N : ℝ} (pos : 0 < M) (h : M^4 ≤ 171*N) :
    4*Real.log M - 6 ≤ Real.log N := by
  have hn : 0 < N := by linarith [show 0 < M^4 by positivity]
  have t := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_mul (by norm_num) hn.ne'] at t
  have c : Real.log 171 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have e := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : (6:ℕ) ≠ 0)
    rw [Real.exp_one_pow] at e
    norm_num at e
    linarith
  norm_num at t
  linarith

noncomputable def heightSize (a d : ℤ) := max |(a:ℝ)| |(d:ℝ)|

theorem reducedStep {a d b c k : ℤ} (cop : IsCoprime a d)
    (pos : 0 < heightSize a d) (hk : 0 < k)
    (red : dbl (a,d) = (k*b,k*c)) :
    4*Real.log (heightSize a d) - 6 ≤ Real.log (heightSize b c) := by
  have hd : k ∣ 37 := divisor cop (by rw [red]; exact dvd_mul_right _ _)
    (by rw [red]; exact dvd_mul_right _ _)
  have le : (k:ℝ) ≤ 37 := by exact_mod_cast Int.le_of_dvd (by decide : (0:ℤ)<37) hd
  have sm (x : ℤ) (hx : |(x:ℝ)| ≤ heightSize b c) :
      |(k:ℝ)*x| ≤ 37*heightSize b c := by
    rw [abs_mul,abs_of_pos (by exact_mod_cast hk : (0:ℝ)<k)]
    exact mul_le_mul le hx (abs_nonneg _) (by norm_num)
  have he := bezout a d
  rw [red] at he
  obtain ⟨e1,e2⟩ := he
  apply drift pos
  refine heightPoly (le_max_left _ _) (le_max_right _ _)
    ?_ pos (sm b (le_max_left _ _)) (sm c (le_max_right _ _)) ?_ ?_
  · rcases le_total |(a:ℝ)| |(d:ℝ)| with h|h
    · exact Or.inr (max_eq_right h).symm
    · exact Or.inl (max_eq_left h).symm
  · exact_mod_cast e1
  · exact_mod_cast e2

#print axioms reducedStep
#print axioms divisor
#print axioms heightPoly
#print axioms drift
end FVLT.Curve37
