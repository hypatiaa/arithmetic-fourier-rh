import SquareShell
open Finset
open private HardPair.SquareShell.shell_width HardPair.SquareShell.in_shell from SquareShell
open private HardPair.Downstream.sqrt_le_power from Downstream
namespace HardPair.ShellRamp
open DivisorPair QuadraticBridge HardPair.SquareShell
noncomputable section

/-- Number of cutoffs in the shell at which the threshold n has been reached. -/
def hits (B n : ℕ) := min (2*B+1) ((B+1)*(B+1)-n)

theorem count_hits (B n : ℕ) :
    #((range (2*B+1)).filter (fun h => n ≤ B*B+h)) = hits B n := by
  have eq : ((range (2*B+1)).filter (fun h => n ≤ B*B+h)) = Ico (n-B*B) (2*B+1) := by
    ext h
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [eq,Nat.card_Ico]
  have : (B+1)*(B+1) = B*B + 2*B+1 := by ring
  unfold hits
  omega

private lemma tally (B n : ℕ) (w : ℝ) :
    (∑ h ∈ range (2*B+1), if n≤B*B+h then w else 0) = (hits B n:ℝ)*w := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,count_hits]

private lemma cutoff {d t cap : ℕ} (hd : 0<d) (ht : t≤cap) :
    K (t/d) = ∑ k ∈ I cap, if k*d≤t then (recip*Z) k else 0 := by
  unfold K pref
  rw [← sum_filter]
  congr 1
  ext k
  simp only [I,mem_filter,mem_Ioc]
  have hk := Nat.le_div_iff_mul_le hd (x:=k) (y:=t)
  have hc := (Nat.div_le_self t d).trans ht
  exact ⟨fun h => ⟨⟨h.1,h.2.trans hc⟩,hk.mp h.2⟩,
    fun h => ⟨h.1.1,hk.mpr h.2⟩⟩

theorem kernel_sum (B d : ℕ) (hd : 0<d) :
    (∑ h ∈ range (2*B+1), K ((B*B+h)/d)) =
      ∑ k ∈ I ((B+1)*(B+1)), (hits B (k*d):ℝ)*(recip*Z) k := by
  trans ∑ h ∈ range (2*B+1), ∑ k ∈ I ((B+1)*(B+1)),
      if k*d≤B*B+h then (recip*Z) k else 0
  · apply sum_congr rfl
    intro h hh
    apply cutoff hd
    have := mem_range.mp hh
    nlinarith
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => tally _ _ _)

def rampForm (B : ℕ) :=
  ∑ a ∈ I B, ∑ b ∈ I B, mu a * mu b *
    ∑ k ∈ I ((B+1)*(B+1)), (hits B (k*(a*b)):ℝ)*(recip*Z) k

theorem full_shell_sum (B : ℕ) : (∑ h ∈ range (2*B+1), Q (B*B+h)) = rampForm B := by
  trans ∑ h ∈ range (2*B+1), rectangle (B*B+h) (I B) (I B) mu
  · apply sum_congr rfl
    intro h hh
    have eq : (B*B+h).sqrt=B := by
      apply le_antisymm
      · apply Nat.le_of_lt_succ
        apply Nat.sqrt_lt.mpr
        have := mem_range.mp hh
        nlinarith
      · exact Nat.le_sqrt.mpr (by omega)
    simp [Q,eq]
  unfold rectangle rampForm
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [← mul_sum,kernel_sum _ _ (Nat.mul_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1)]

/-- One explicit arithmetic estimate on a signed integer-product sum suffices. -/
theorem rh_of_ramp_lower (h : ∃ C : ℝ, 0≤C ∧ ∀ B : ℕ,
    -(C*(B:ℝ))*((2*B+1:ℕ):ℝ) ≤ rampForm B) : RiemannHypothesis := by
  apply rh_of_shell_average
  simpa only [shellAverage,full_shell_sum] using h

def negMean (B : ℕ) : ℝ := -rampForm B / ((2*B+1:ℕ):ℝ)

/-- The whole-shell mean recovers the harmonic signed row to square-root accuracy. -/
theorem mean_tracks_row : ∃ D : ℝ, 0≤D ∧ ∀ t : ℕ,
    |(OuterMatching.signedRow t:ℝ) - negMean t.sqrt| ≤ D*(t.sqrt:ℝ) := by
  obtain ⟨a,ha,hA⟩ := A_sqrt
  refine ⟨2+2*a,by positivity,fun t => ?_⟩
  let B := t.sqrt
  let s : ℝ := OuterMatching.signedRow t
  let d := (2+2*a)*(B:ℝ)
  have point (h : ℕ) (hh : h∈range (2*B+1)) : |s+Q (B*B+h)| ≤ d := by
    let u := B*B+h
    have hu : u.sqrt=B := HardPair.SquareShell.in_shell B h hh
    have diff := abs_le.mp (HardPair.SquareShell.shell_width (t:=t) rfl hu)
    have eq := divisor_pair_identity u
    rw [full_signed_identity u] at eq
    have a' := abs_le.mp (hA u)
    rw [hu] at a'
    change |(OuterMatching.signedRow t:ℝ)+Q u| ≤ (2+2*a)*(B:ℝ)
    apply abs_le.mpr
    constructor <;> nlinarith
  have tot := (abs_sum_le_sum_abs (fun h => s+Q (B*B+h)) (range (2*B+1))).trans
    (sum_le_sum (fun h hh => point h hh))
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,full_shell_sum] at tot
  have pos : (0:ℝ) < ((2*B+1:ℕ):ℝ) := by positivity
  change |s - negMean B| ≤ d
  unfold negMean
  have e : s - -rampForm B / ((2*B+1:ℕ):ℝ) =
      (((2*B+1:ℕ):ℝ)*s + rampForm B)/((2*B+1:ℕ):ℝ) := by
    field_simp
    ring
  rw [e,abs_div,abs_of_pos pos]
  exact (div_le_iff₀ pos).mpr (by simpa only [mul_comm d _] using tot)

open HardPair.Downstream
/-- For the eventual lower bound on the mean it suffices to use the left endpoint B². -/
def meanLower (a : ℝ) : Prop := ∃ C : ℝ, 0≤C ∧ ∀ᶠ B : ℕ in Filter.atTop,
  negMean B ≤ C*((B*B:ℕ):ℝ)^a

theorem mean_iff_upper {a : ℝ} (ha : 1/2≤a) : meanLower a ↔ UpperPower R a := by
  rw [upper_remainder_iff_scalar ha]
  obtain ⟨D,hD,htrack⟩ := mean_tracks_row
  constructor <;> rintro ⟨C,hC,h⟩
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [Filter.eventually_ge_atTop (N*N),Filter.eventually_ge_atTop 1] with t ht h1
    have hu := hN t.sqrt (Nat.le_sqrt.mpr ht)
    have cmp : ((t.sqrt*t.sqrt:ℕ):ℝ)^a ≤ (t:ℝ)^a :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sqrt_le t) (by linarith)
    have gap := (abs_le.mp (htrack t)).2
    rw [signedRow_eq_S_one] at gap
    nlinarith [mul_le_mul_of_nonneg_left cmp hC,
      mul_le_mul_of_nonneg_left (HardPair.Downstream.sqrt_le_power h1 ha) hD]
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [Filter.eventually_ge_atTop N,Filter.eventually_ge_atTop 1] with B hB h1
    have one : 1≤B*B := by nlinarith
    have s := hN (B*B) (by nlinarith : N≤B*B)
    have gap := (abs_le.mp (htrack (B*B))).1
    have cmp := HardPair.Downstream.sqrt_le_power one ha
    rw [signedRow_eq_S_one,Nat.sqrt_eq] at gap
    rw [Nat.sqrt_eq] at cmp
    nlinarith [mul_le_mul_of_nonneg_left cmp hD]

theorem mean_lower_iff_RH :
    (∀ ε : ℝ, 0<ε → meanLower (1/2+ε)) ↔ RiemannHypothesis := by
  rw [← upper_remainder_iff_riemannHypothesis]
  exact forall_congr' (fun ε => forall_congr' (fun h => mean_iff_upper (by linarith)))

end
end HardPair.ShellRamp
