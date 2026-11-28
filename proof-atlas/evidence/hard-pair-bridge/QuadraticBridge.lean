import FiveCredit
open Finset
noncomputable section
namespace QuadraticBridge
open DivisorPair

def rectangle (t : ℕ) (s v : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ v, w a * w b * K (t/(a*b))

def Q (t : ℕ) := rectangle t (I t.sqrt) (I t.sqrt) mu

theorem full_signed_identity (t : ℕ) : R t = -Q t - diagonal t := by
  have h := divisor_pair_identity t
  rw [row_eq,harmonic_pair] at h
  unfold Q rectangle
  linarith

theorem lower_quadratic_iff : FiveCredit.upperSqrt R ↔ FiveCredit.upperSqrt (fun t => -Q t) := by
  constructor <;> rintro ⟨c,hc,h⟩
  · refine ⟨c+9,by positivity, fun t => ?_⟩
    have := full_signed_identity t
    have d := diagonal_sqrt t
    nlinarith [h t]
  · refine ⟨c,hc,fun t => ?_⟩
    rw [full_signed_identity]
    have := (diagonal_sqrt t).1
    linarith [h t]

def leftBand (m : ℕ) := Ioc (62*m) (63*m)
def rightBand (m : ℕ) := Ioc (75*m) (76*m)
def bandForm (t m : ℕ) (w : ℕ → ℝ) :=
  let s := leftBand m
  let v := rightBand m
  rectangle t s s w + rectangle t s v w + rectangle t v s w + rectangle t v v w

private lemma floor_band {m t a b L U V W k : ℕ}
    (hm : 0 < m) (lo : 10000*(m*m)≤t) (hi : t≤11000*(m*m))
    (ha : a∈Ioc (L*m) (U*m)) (hb : b∈Ioc (V*m) (W*m))
    (lk : k*(U*W)≤10000) (uk : 11000<(k+1)*(L*V)) : t/(a*b)=k := by
  obtain ⟨al,au⟩ := mem_Ioc.mp ha
  obtain ⟨bl,bu⟩ := mem_Ioc.mp hb
  have pos := Nat.mul_pos (Nat.zero_lt_of_lt al) (Nat.zero_lt_of_lt bl)
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    calc
      t ≤ 11000*(m*m) := hi
      _ < ((k+1)*(L*V))*(m*m) := Nat.mul_lt_mul_of_pos_right uk (Nat.mul_pos hm hm)
      _ = (k+1)*((L*m)*(V*m)) := by ring
      _ ≤ (k+1)*(a*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul al.le bl.le)
  · apply (Nat.le_div_iff_mul_le pos).mpr
    calc
      k*(a*b) ≤ k*((U*m)*(W*m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul au bu)
      _ = (k*(U*W))*(m*m) := by ring
      _ ≤ 10000*(m*m) := Nat.mul_le_mul_right _ lk
      _ ≤ t := lo

private lemma kernel_values : K 1=1 ∧ K 2=5/2 := by
  have a : I 1 = {1} := by decide
  have b : I 2 = {1,2} := by decide
  rw [K_eq,K_eq,a,b]
  norm_num

private lemma flat {t : ℕ} {s v : Finset ℕ} {k : ℕ} (w : ℕ → ℝ)
    (h : ∀ a∈s, ∀ b∈v, t/(a*b)=k) : rectangle t s v w =
    (∑ a ∈ s,w a)*(∑ b ∈ v,w b)*K k := by
  simp only [rectangle,sum_mul,mul_sum]
  rw [sum_comm (s:=v) (t:=s)]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [h a ha b hb]

/-- Two bands on which the floor kernel has a negative direction. Holds for every real weight. -/
theorem two_band_identity {t m : ℕ} (hm : 0 < m)
    (lo : 10000*(m*m)≤t) (hi : t≤11000*(m*m)) (w : ℕ → ℝ) :
    let u := ∑ a ∈ leftBand m, w a
    let v := ∑ b ∈ rightBand m, w b
    bandForm t m w = 5/2*(u+v)^2 - 3/2*v^2 := by
  dsimp only [bandForm,leftBand,rightBand]
  rw [flat (k:=2) w (fun _ ha _ hb => floor_band hm lo hi (show _ ∈ Ioc (62*m) (63*m) from ha)
        (show _ ∈ Ioc (62*m) (63*m) from hb) (by decide) (by decide)),
      flat (k:=2) w (fun _ ha _ hb => floor_band hm lo hi (show _ ∈ Ioc (62*m) (63*m) from ha)
        (show _ ∈ Ioc (75*m) (76*m) from hb) (by decide) (by decide)),
      flat (k:=2) w (fun _ ha _ hb => floor_band hm lo hi (show _ ∈ Ioc (75*m) (76*m) from ha)
        (show _ ∈ Ioc (62*m) (63*m) from hb) (by decide) (by decide)),
      flat (k:=1) w (fun _ ha _ hb => floor_band hm lo hi (show _ ∈ Ioc (75*m) (76*m) from ha)
        (show _ ∈ Ioc (75*m) (76*m) from hb) (by decide) (by decide)),
      kernel_values.1,kernel_values.2]
  ring

/-- Equal and opposite unit weights give a negative quadratic contribution at every scale. -/
theorem balanced_negative (m : ℕ) (hm : 0 < m) :
    bandForm (10000*(m*m)) m (fun a => if a ∈ leftBand m then (1:ℝ) else -1) =
      -(3/2)*(m:ℝ)^2 := by
  have sep {a} (h : a∈rightBand m) : a∉leftBand m := by
    intro ha
    have := (mem_Ioc.mp h).1
    have := (mem_Ioc.mp ha).2
    omega
  rw [two_band_identity hm le_rfl (by omega)]
  have hl : (∑ a ∈ leftBand m, (if a∈leftBand m then (1:ℝ) else -1)) = m := by
    rw [sum_congr rfl (fun a (h : a∈leftBand m) => ite_eq_left (t:= (1:ℝ)) (e:= -1) h)]
    simp [leftBand,show 63*m-62*m=m by omega]
  have hr : (∑ a ∈ rightBand m, (if a∈leftBand m then (1:ℝ) else -1)) = -(m:ℝ) := by
    rw [sum_congr rfl (fun a (h : a∈rightBand m) => ite_eq_right (t:= (1:ℝ)) (e:= -1) (sep h))]
    simp [rightBand,show 76*m-75*m=m by omega]
  rw [hl,hr]
  ring

end QuadraticBridge
