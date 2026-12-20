import EvenPlaces37
namespace FVLT.Curve37.Two
noncomputable section
set_option maxHeartbeats 1800000

/-- At a root use the derivative of x³−x+1/4. -/
def realEntry (x t : ℝ) := if x=t then 3*t^2-1 else x-t

def RealAdmissible (A : K37) : Prop :=
  (∀ σ : K37 →+* ℝ, 0 < σ A) ∨
  ∃ x : ℝ, 0 ≤ cubic x ∧ ∀ σ : K37 →+* ℝ,
    ∃ z : ℝ, σ A = realEntry x (σ r37) * z^2

theorem entries (x : ℝ) (h : 0 ≤ cubic x) :
    0 < realEntry x low ∧ 0 < realEntry x mid * realEntry x high := by
  have l : low ∈ Set.Ioo (-(6:ℝ)/5) (-1) := roots.1.choose_spec.1
  have m : mid ∈ Set.Ioo ((1:ℝ)/5) (3/10) := roots.2.1.choose_spec.1
  have t : high ∈ Set.Ioo ((4:ℝ)/5) (9/10) := roots.2.2.choose_spec.1
  have a : 0 < 3*low^2-1 := by nlinarith [l.2]
  have b : 3*mid^2-1 < 0 := by nlinarith [m.1,m.2]
  have c : 0 < 3*high^2-1 := by nlinarith [t.1]
  have ll := lm37
  have mm := mh37
  rcases h.eq_or_lt with he|hp
  · rw [cubicFactors] at he
    have hz : x=low ∨ x=mid ∨ x=high := by
      have he2 := he.symm
      simp only [mul_eq_zero,sub_eq_zero,show (4:ℝ) ≠ 0 by norm_num, false_or] at he2
      tauto
    rcases hz with rfl|rfl|rfl
    · simp only [realEntry, ll.ne, (ll.trans mm).ne]
      exact ⟨a,mul_pos_of_neg_of_neg (sub_neg.mpr ll) (sub_neg.mpr (ll.trans mm))⟩
    · simp only [realEntry, ll.ne', mm.ne]
      exact ⟨sub_pos.mpr ll,mul_pos_of_neg_of_neg b (sub_neg.mpr mm)⟩
    · simp only [realEntry, (ll.trans mm).ne', mm.ne']
      exact ⟨sub_pos.mpr (ll.trans mm),mul_pos (sub_pos.mpr mm) c⟩
  · rcases (positiveLocus x).mp hp with e|e
    · simp only [realEntry,e.1.ne',e.2.ne, (e.2.trans mm).ne]
      exact ⟨sub_pos.mpr e.1,mul_pos_of_neg_of_neg (sub_neg.mpr e.2) (sub_neg.mpr (e.2.trans mm))⟩
    · have j : high < x := e
      simp only [realEntry,j.ne',(mm.trans j).ne',(ll.trans (mm.trans j)).ne']
      exact ⟨sub_pos.mpr (ll.trans (mm.trans j)),mul_pos (sub_pos.mpr (mm.trans j)) (sub_pos.mpr j)⟩

theorem branchLabels (A : K37) (ha : A ≠ 0) (he : EvenPlaces A) (hr : RealAdmissible A) :
    ∃ c : Bool, ∃ z : K37, z ≠ 0 ∧ A = value (label c) * z^2 := by
  obtain ⟨u,z,hz,hu⟩ := evenUnit A ha he
  obtain ⟨a,b,c,y,hy,h⟩ := unitsEight37 u
  have eq : A = unitRep a b c r37 * (y*z)^2 := by rw [hu,h,mul_pow,mul_assoc]
  let l := s37 0
  let m := s37 1
  let t := s37 2
  have hl : l r37 = low := vals 0
  have hm : m r37 = mid := vals 1
  have ht : t r37 = high := vals 2
  have signs : 0 < l A ∧ 0 < m A * t A := by
    rcases hr with pos|⟨x,hx,f⟩
    · exact ⟨pos l,mul_pos (pos m) (pos t)⟩
    obtain ⟨i,hi⟩ := f l
    obtain ⟨j,hj⟩ := f m
    obtain ⟨k,hk⟩ := f t
    rw [hl] at hi
    rw [hm] at hj
    rw [ht] at hk
    have e := entries x hx
    refine ⟨lt_of_le_of_ne ?_ ((map_ne_zero l).mpr ha).symm,?_⟩
    · rw [hi]; exact mul_nonneg e.1.le (sq_nonneg _)
    · refine lt_of_le_of_ne ?_ (mul_ne_zero ((map_ne_zero m).mpr ha) ((map_ne_zero t).mpr ha)).symm
      rw [hj,hk,mul_mul_mul_comm]
      exact mul_nonneg e.2.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have eval (σ : K37 →+* ℝ) : σ A = unitRep a b c (σ r37) * (σ (y*z))^2 := by
    rw [eq,map_mul,map_pow]
    simp [unitRep,U,V,map_ofNat,apply_ite σ]
  rw [eval l,eval m,eval t,hl,hm,ht,mul_mul_mul_comm (unitRep a b c mid)] at signs
  have ok : realAllowed a b c :=
    ⟨pos_of_mul_pos_left signs.1 (sq_nonneg _),
      pos_of_mul_pos_left signs.2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))⟩
  obtain ⟨rfl,rfl⟩ := (filterUnits _ _ _).mp ok
  exact ⟨c,y*z,mul_ne_zero hy hz,eq⟩
#print axioms branchLabels
end
end FVLT.Curve37.Two
