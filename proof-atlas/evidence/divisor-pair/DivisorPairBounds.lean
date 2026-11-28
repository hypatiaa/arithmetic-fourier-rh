import DivisorPair
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius Topology
open private PrimeFirst.mertens_global from PrimeFirst
namespace DivisorPair
noncomputable section

private def s2 (n : ℕ) := ∑ k ∈ I n, (1:ℝ)/(k:ℝ)^2

private lemma s2_bounds (m : ℕ) (hm : 0 < m) : s2 m ≤ z2 ∧ z2 ≤ s2 m + (m:ℝ)⁻¹ := by
  constructor
  · exact hasSum_zeta_two.summable.sum_le_tsum (I m) (fun _ _ => by positivity) |>.trans_eq hasSum_zeta_two.tsum_eq
  have lim : Tendsto s2 atTop (𝓝 z2) := by
    have h := hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    apply h.congr
    intro n
    change (∑ k ∈ range (n+1), (1:ℝ)/(k:ℝ)^2) = _
    rw [show range (n+1) = insert 0 (I n) by ext k; simp [I]]
    rw [sum_insert (by simp [I])]
    simp [s2]
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop m] with n hn
  have split := sum_Ioc_consecutive (fun k : ℕ => (1:ℝ)/(k:ℝ)^2) (Nat.zero_le m) hn
  have tail := sum_Ioc_inv_sq_le_sub (α:=ℝ) hm.ne' hn
  simp only [one_div] at split ⊢
  unfold s2 at *
  simp only [one_div] at *
  linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) n)]

theorem defect_range {t d : ℕ} (hd : 0<d) (ht : d≤t) :
    1/4 ≤ defect t d ∧ defect t d ≤ 3 + Real.log ((t:ℝ)/d) := by
  let v : ℝ := (t:ℝ)/d
  let m := t/d
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have hm : 0 < m := Nat.div_pos ht hd
  have mp : (0:ℝ)< m := by exact_mod_cast hm
  have hv : 1≤v := (one_le_div dp).mpr (by exact_mod_cast ht)
  have mf : ⌊v⌋₊=m := Nat.floor_div_eq_div ..
  have hsmall : v < (m:ℝ)+1 := mf ▸ Nat.lt_floor_add_one v
  have hsum : 0 ≤ v*s2 m - K m ∧ v*s2 m-K m ≤ H m := by
    rw [s2,K_eq,mul_sum,← sum_sub_distrib]
    have bounds (k : ℕ) (hk : k∈I m) :
        0 ≤ v*(1/(k:ℝ)^2) - ((m/k:ℕ):ℝ)/k ∧
        v*(1/(k:ℝ)^2) - ((m/k:ℕ):ℝ)/k ≤ (k:ℝ)⁻¹ := by
      have kp : 0<(k:ℝ) := by exact_mod_cast (mem_Ioc.mp hk).1
      have fk : ⌊v/(k:ℝ)⌋₊=m/k := by rw [Nat.floor_div_natCast,mf]
      have lo := Nat.floor_le (show 0≤v/(k:ℝ) by positivity)
      have hi := Nat.lt_floor_add_one (v/(k:ℝ))
      rw [fk] at lo hi
      rw [show v*(1/(k:ℝ)^2) - ((m/k:ℕ):ℝ)/k = (v/k-((m/k:ℕ):ℝ))/k by ring]
      constructor
      · exact div_nonneg (sub_nonneg.mpr lo) kp.le
      · rw [← one_div,div_le_div_iff_of_pos_right kp]
        linarith
    exact ⟨sum_nonneg (fun k hk => (bounds k hk).1),sum_le_sum (fun k hk => (bounds k hk).2)⟩
  have tail : (m:ℝ) * (1/(2*(m:ℝ))^2) ≤ z2 - s2 m := by
    have ht2 : m ≤ 2*m := by omega
    have split := sum_Ioc_consecutive (fun k : ℕ => (1:ℝ)/(k:ℝ)^2) (Nat.zero_le m) ht2
    have cmp : (∑ _k ∈ Ioc m (2*m), (1:ℝ)/(2*(m:ℝ))^2) ≤
        ∑ k ∈ Ioc m (2*m), (1:ℝ)/(k:ℝ)^2 := by
      apply sum_le_sum
      intro k hk
      have hkp : (0:ℝ)<k := by exact_mod_cast hm.trans (mem_Ioc.mp hk).1
      have hk2 : (k:ℝ)≤2*m := by exact_mod_cast (mem_Ioc.mp hk).2
      gcongr
    simp only [sum_const,Nat.card_Ioc,show 2*m-m=m by omega,nsmul_eq_mul] at cmp
    have leZ := (s2_bounds (2*m) (by omega)).1
    unfold s2 at *
    linarith
  have gap : (1:ℝ)/4 ≤ (z2-s2 m)*m := by
    have h := mul_le_mul_of_nonneg_right tail mp.le
    convert h using 1
    field_simp
    ring
  have zb := s2_bounds m hm
  have mone : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : v/m ≤ 2 := (div_le_iff₀ mp).mpr (by linarith)
  have hh := harmonic_floor_le_one_add_log v hv
  rw [mf,← H_eq] at hh
  change 1/4 ≤ z2*(t:ℝ)/d-K m ∧ _
  rw [show z2*(t:ℝ)/d=z2*v by dsimp [v];ring]
  change _ ∧ z2*(t:ℝ)/d-K m ≤ _
  rw [show z2*(t:ℝ)/d=z2*v by dsimp [v];ring]
  have hz := mul_le_mul_of_nonneg_left zb.2 (by linarith : 0≤v)
  rw [div_eq_mul_inv] at hp
  constructor
  · have mv : (m:ℝ)≤v := mf ▸ Nat.floor_le (by linarith : 0≤v)
    nlinarith [mul_le_mul_of_nonneg_left mv (sub_nonneg.mpr zb.1)]
  · change _ ≤ 3+Real.log v
    nlinarith

theorem defect_bounds {t d : ℕ} (hd : 0<d) (ht : d≤t) :
    0 ≤ defect t d ∧ defect t d ≤ 3 + Real.log ((t:ℝ)/d) :=
  ⟨(by norm_num : (0:ℝ)≤1/4).trans (defect_range hd ht).1,(defect_range hd ht).2⟩

private lemma scale_log {t : ℕ} (ht : 0<t) :
    Real.log t ≤ 4+2*Real.log t.sqrt := by
  let B := t.sqrt
  have bpos : 0<B := Nat.le_sqrt.mpr (by simpa using (show 1≤t from ht))
  have q := Nat.lt_succ_sqrt t
  have ht4 : t ≤ 4*B*B := by
    have h : B+1≤2*B := by omega
    exact (Nat.le_of_lt q).trans ((Nat.mul_le_mul h h).trans_eq (by ring))
  have r : (t:ℝ) ≤ 4*(B:ℝ)*B := by exact_mod_cast ht4
  have bp : (0:ℝ)<B := by exact_mod_cast bpos
  have h := Real.log_le_log (by exact_mod_cast ht) r
  rw [Real.log_mul (by positivity) bp.ne',Real.log_mul (by norm_num) bp.ne'] at h
  have h4 := Real.log_le_self (by norm_num : (0:ℝ)≤4)
  dsimp [B] at *
  linarith

private lemma log_sum (B : ℕ) : ∑ a ∈ I B, (Real.log B - Real.log a) ≤ B := by
  rw [sum_sub_distrib]
  simp only [sum_const,I,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  linarith [Real.le_sum_log_nat B]

theorem diagonal_sqrt (t : ℕ) :
    0 ≤ diagonal t ∧ diagonal t ≤ 9 * (t.sqrt:ℝ) := by
  by_cases ht : t=0
  · simp [ht,diagonal,I]
  have hp := Nat.pos_of_ne_zero ht
  have bound (a : ℕ) (ha : a∈I t.sqrt) :
      0 ≤ mu a ^ 2 * defect t (a*a) ∧
      mu a ^ 2 * defect t (a*a) ≤ 7 + 2*(Real.log t.sqrt-Real.log a) := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp ha
    have ap : 0<(a:ℝ) := by exact_mod_cast h1
    have hm : |mu a|≤1 := by change |((μ a : ℤ):ℝ)| ≤ 1; exact_mod_cast abs_moebius_le_one (n:=a)
    have d := defect_bounds (Nat.mul_pos h1 h1) ((Nat.mul_le_mul h2 h2).trans (Nat.sqrt_le t))
    have hv := mul_le_mul_of_nonneg_right (show mu a^2 ≤ 1 by nlinarith [sq_abs (mu a),abs_nonneg (mu a),mul_self_le_mul_self (abs_nonneg (mu a)) hm]) d.1
    rw [Nat.cast_mul,Real.log_div (by exact_mod_cast ht) (by positivity),Real.log_mul ap.ne' ap.ne'] at d
    exact ⟨mul_nonneg (sq_nonneg _) d.1,by linarith [scale_log hp]⟩
  refine ⟨sum_nonneg (fun a ha => (bound a ha).1),(sum_le_sum (fun a ha => (bound a ha).2)).trans ?_⟩
  rw [sum_add_distrib,← mul_sum]
  simp only [sum_const,I,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  linarith [log_sum t.sqrt]

private lemma centered (t : ℕ) (ht : 0<t) :
    |A t - (∑ a ∈ I t.sqrt, mu a) * Real.log ((t:ℝ)/t.sqrt)| ≤ 2*(t.sqrt:ℝ) := by
  let B := t.sqrt
  have bp : (0:ℝ)<B := by exact_mod_cast (Nat.le_sqrt.mpr (by simpa using (show 1≤t from ht)) : 1≤t.sqrt)
  have tp : (0:ℝ)<t := by exact_mod_cast ht
  unfold A
  rw [sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:= fun a : ℕ => 1+(Real.log B-Real.log a)) ?_).trans ?_)
  · intro a ha
    obtain ⟨ha1,ha2⟩ := mem_Ioc.mp ha
    have ap : 0<(a:ℝ) := by exact_mod_cast ha1
    have at' := ha2.trans (Nat.sqrt_le_self t)
    have v1 : 1≤(t:ℝ)/a := (one_le_div ap).mpr (by exact_mod_cast at')
    have lo := log_le_harmonic_floor ((t:ℝ)/a) (by positivity)
    have hi := harmonic_floor_le_one_add_log ((t:ℝ)/a) v1
    rw [Nat.floor_div_eq_div,← H_eq,Real.log_div tp.ne' ap.ne'] at lo hi
    have ab := Real.log_le_log ap (show (a:ℝ)≤B by exact_mod_cast ha2)
    have hm : |mu a|≤1 := by change |((μ a : ℤ):ℝ)| ≤ 1; exact_mod_cast abs_moebius_le_one (n:=a)
    change |mu a * H (t/a) - mu a * Real.log ((t:ℝ)/B)| ≤ _
    rw [← mul_sub,abs_mul,Real.log_div tp.ne' bp.ne',abs_of_nonneg (by linarith : 0≤H (t/a)-(Real.log t-Real.log B))]
    exact (mul_le_of_le_one_left (by linarith) hm).trans (by linarith)
  · rw [sum_add_distrib]
    simp only [sum_const,I,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one]
    linarith [log_sum B]

theorem A_sqrt : ∃ C : ℝ, 0≤C ∧ ∀ t : ℕ, |A t| ≤ C * (t.sqrt:ℝ) := by
  obtain ⟨a,C,ha,_,hc,h⟩ := PrimeFirst.mertens_global
  let L := 4 + 2/a^2
  have hL : 0≤L := by dsimp [L]; positivity
  refine ⟨2+C*L,by positivity,fun t => ?_⟩
  by_cases ht : t=0
  · simp [ht,A,I]
  let B := t.sqrt
  have ht' := Nat.pos_of_ne_zero ht
  have hb : 1≤B := Nat.le_sqrt.mpr (by simpa using (show 1≤t from ht'))
  have bp : 0<(B:ℝ) := by exact_mod_cast hb
  have tp : 0<(t:ℝ) := by exact_mod_cast ht'
  let x := Real.sqrt (Real.log B)
  have xx : x^2=Real.log B := Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hb))
  have ax : 0≤a*x := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have e1 := Real.one_le_exp ax
  have e2 := Real.quadratic_le_exp_of_nonneg ax
  have q : Real.log B ≤ (2/a^2)*Real.exp (a*x) := by
    rw [← xx, div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ha)]
    nlinarith
  have logUpper : Real.log ((t:ℝ)/B) ≤ L*Real.exp (a*x) := by
    rw [Real.log_div tp.ne' bp.ne']
    have hh := scale_log ht'
    change Real.log t ≤ 4+2*Real.log B at hh
    dsimp [L]
    nlinarith
  have logPos : 0≤Real.log ((t:ℝ)/B) := Real.log_nonneg ((one_le_div bp).mpr (by exact_mod_cast Nat.sqrt_le_self t))
  let M := ∑ k ∈ I B, mu k
  have hm : |M| * Real.exp (a*x)≤C*B := h B
  have center := centered t ht'
  change |A t-M*Real.log ((t:ℝ)/B)|≤2*(B:ℝ) at center
  have mlog := mul_le_mul_of_nonneg_left logUpper (abs_nonneg M)
  have msize := mul_le_mul_of_nonneg_right hm hL
  rw [show A t = (A t-M*Real.log ((t:ℝ)/B))+M*Real.log ((t:ℝ)/B) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg logPos]
  change _ ≤ (2+C*L)*(B:ℝ)
  nlinarith

end
end DivisorPair
