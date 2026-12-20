import Cover37
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
namespace FVLT.Curve37.Two
open NumberField NumberField.Units NumberField.InfinitePlace
noncomputable section
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [NumberField K]

abbrev UnitBits (F : Type) [Field F] [NumberField F] :=
  Bool × (Fin (NumberField.Units.rank F) → Bool)

def bitsRep (v : UnitBits K) : (𝓞 K)ˣ :=
  (if v.1 then -1 else 1) * ∏ i, if v.2 i then fundSystem K i else 1

theorem bitsCard (d : Module.finrank ℚ K = 3) : Fintype.card (UnitBits K) ≤ 8 := by
  have h := card_add_two_mul_card_eq_rank K
  have hr : NumberField.Units.rank K ≤ 2 := by
    rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  simp [UnitBits]
  exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) hr)) (by decide)

theorem bitsCover (d : Module.finrank ℚ K = 3) (x : (𝓞 K)ˣ) :
    ∃ v : UnitBits K, ∃ y : (𝓞 K)ˣ, x = bitsRep v * y^2 := by
  obtain ⟨⟨z,f⟩,hz,_⟩ := exist_unique_eq_mul_prod K x
  change x = (z : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ f i at hz
  have ht : ∃ a : Bool, (z : (𝓞 K)ˣ) = if a then -1 else 1 := by
    rcases torsion_eq_one_or_neg_one_of_odd_finrank (K:=K) (by rw [d]; decide) z with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨a,ha⟩ := ht
  refine ⟨(a,fun i => decide (f i % 2 = 1)), ∏ i, fundSystem K i ^ (f i / 2), ?_⟩
  rw [hz,ha,bitsRep,mul_assoc,← Finset.prod_pow,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change fundSystem K i ^ f i = (if decide (f i % 2 = 1) then fundSystem K i else 1) * _
  rw [← zpow_natCast, ← zpow_mul]
  by_cases h : f i % 2 = 1
  · simp only [h,decide_true,ite_true]
    conv_rhs => lhs; rw [← zpow_one (fundSystem K i)]
    rw [← zpow_add]
    congr 1
    omega
  · simp only [h,decide_false, Bool.false_eq_true,ite_false,one_mul]
    congr 1
    omega
open Polynomial
omit [NumberField K] in
theorem tIntegral (r : K) (hr : 4*r^3-4*r+1 = 0) : IsIntegral ℤ (2*r) := by
  refine ⟨Polynomial.X^3 + (C (-4)*Polynomial.X + C 2), ?_, ?_⟩
  · apply monic_X_pow_add
    compute_degree!
  · simp
    linear_combination 2*hr

omit [NumberField K] in
theorem uvIntegral (r : K) (hr : 4*r^3-4*r+1 = 0) :
    ∃ u v : (𝓞 K)ˣ, (u.val : K) = U r ∧ (v.val : K) = V r := by
  let t : 𝓞 K := ⟨2*r,tIntegral r hr⟩
  let a := t^2-3
  let b := t-1
  let i := 1-2*t-t^2
  let j := t^2+t-3
  have ha : (a : K) = U r := by
    change algebraMap (𝓞 K) K (t^2-3) = _
    rw [map_sub,map_pow,map_ofNat]
    change (2*r)^2-3 = _
    unfold U
    ring
  have hb : (b : K) = V r := by
    change algebraMap (𝓞 K) K (t-1) = _
    rw [map_sub,map_one]
    rfl
  have ai : a*i = 1 := by
    apply Subtype.ext
    change ((↑(a*i) : K) = ((↑(1:𝓞 K)):K))
    change algebraMap (𝓞 K) K (a*(1-2*t-t^2)) = _
    simp only [map_mul,map_sub,map_one,map_ofNat,map_pow,a]
    change ((2*r)^2-3) * (1-2*(2*r)-(2*r)^2) = 1
    rw [show (2*r)^2-3 = U r by unfold U; ring]
    convert (inverses r hr).1 using 2; ring
  have bj : b*j = 1 := by
    apply Subtype.ext
    change ((↑(b*j) : K) = ((↑(1:𝓞 K)):K))
    change algebraMap (𝓞 K) K (b*(t^2+t-3)) = _
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,b,map_one]
    change (V r) * ((2*r)^2+(2*r)-3) = 1
    convert (inverses r hr).2 using 2; ring
  exact ⟨⟨a,i,ai,(mul_comm _ _).trans ai⟩,⟨b,j,bj,(mul_comm _ _).trans bj⟩,ha,hb⟩

def signs37 (lo mi hi : K →+* ℝ) (x : K) : Bool × Bool × Bool :=
  (decide (0 < lo x),decide (0 < mi x),decide (0 < hi x))

omit [NumberField K] in
theorem signsRep (r : K) (lo mi hi : K →+* ℝ) (hlo : lo r = low) (hmi : mi r = mid)
    (hhi : hi r = high) (a b c : Bool) :
    signs37 lo mi hi (unitRep a b c r) =
    (!(a ^^ b),!(a ^^ b ^^ c),!(a ^^ c)) := by
  obtain ⟨ul,um,uh,vl,vm,vh⟩ := unitSigns
  have l := mul_neg_of_neg_of_pos vl ul
  have m := mul_pos_of_neg_of_neg vm um
  have h := mul_neg_of_pos_of_neg vh uh
  have fl (g : K →+* ℝ) : g (U r) = U (g r) := by simp [U,map_ofNat]
  have gl (g : K →+* ℝ) : g (V r) = V (g r) := by simp [V,map_ofNat]
  cases a <;> cases b <;> cases c <;>
    simp [unitRep,signs37,fl,gl,hlo,hmi,hhi,ul,um,uh,vl,vm,vh,l,m,h,
      not_lt.mpr ul.le,not_lt.mpr um.le,not_lt.mpr uh.le,not_lt.mpr vl.le,
      not_lt.mpr vm.le,not_lt.mpr vh.le,not_lt.mpr l.le,not_lt.mpr m.le,not_lt.mpr h.le]

abbrev ThreeBits := Bool × Bool × Bool

def threeSigns (t : ThreeBits) : ThreeBits :=
  (!(t.1 ^^ t.2.1), !(t.1 ^^ t.2.1 ^^ t.2.2), !(t.1 ^^ t.2.2))

theorem threeSigns_inj : Function.Injective threeSigns := by
  unfold Function.Injective
  decide

def valueUnit37 (u : (𝓞 K)ˣ) := algebraMap (𝓞 K) K u.val

theorem bitsField (d : Module.finrank ℚ K = 3) (x : (𝓞 K)ˣ) :
    ∃ v : UnitBits K, ∃ y : K, y ≠ 0 ∧
      valueUnit37 x = valueUnit37 (bitsRep v) * y^2 := by
  obtain ⟨v,u,hu⟩ := bitsCover d x
  refine ⟨v,valueUnit37 u,NumberField.Units.coe_ne_zero u,?_⟩
  simp only [hu,valueUnit37,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow]

omit [NumberField K] in
theorem signsSquare (lo mi hi : K →+* ℝ) (x y : K) (hy : y ≠ 0) :
    signs37 lo mi hi (x * y^2) = signs37 lo mi hi x := by
  have h (f : K →+* ℝ) : 0 < f (x*y^2) ↔ 0 < f x := by
    rw [map_mul,map_pow]
    exact mul_pos_iff_of_pos_right (sq_pos_of_ne_zero ((_root_.map_ne_zero f).mpr hy))
  simp only [signs37, h]

theorem globalUnits37 (d : Module.finrank ℚ K = 3) (r : K) (hr : 4*r^3-4*r+1 = 0)
    (lo mi hi : K →+* ℝ) (hlo : lo r = low) (hmi : mi r = mid)
    (hhi : hi r = high) (x : (𝓞 K)ˣ) :
    ∃ a b c : Bool, ∃ z : K, z ≠ 0 ∧ (x.val : K) = unitRep a b c r * z^2 := by
  obtain ⟨u,v,hu,hv⟩ := uvIntegral r hr
  have h : ∀ t : ThreeBits, ∃ w : UnitBits K, ∃ y : K, y ≠ 0 ∧
      unitRep t.1 t.2.1 t.2.2 r = valueUnit37 (bitsRep w) * y^2 := by
    rintro ⟨a,b,c⟩
    let q : (𝓞 K)ˣ := (if a then -1 else 1) * (if b then v else 1) * (if c then u else 1)
    have eq : unitRep a b c r = valueUnit37 q := by
      change algebraMap (𝓞 K) K u.val = U r at hu
      change algebraMap (𝓞 K) K v.val = V r at hv
      cases a <;> cases b <;> cases c <;> simp [valueUnit37,q,unitRep,hu,hv]
    change ∃ w : UnitBits K, ∃ y : K, y ≠ 0 ∧ unitRep a b c r = _
    rw [eq]
    exact bitsField d q
  choose codes y hy he using h
  have hs (t : ThreeBits) : threeSigns t = signs37 lo mi hi (valueUnit37 (bitsRep (codes t))) := by
    exact (signsRep r lo mi hi hlo hmi hhi t.1 t.2.1 t.2.2).symm.trans
      ((congrArg (signs37 lo mi hi) (he t)).trans (signsSquare lo mi hi _ _ (hy t)))
  have inj : Function.Injective codes := by
    intro i j e
    apply threeSigns_inj
    rw [hs,hs,e]
  have sur := ((Fintype.bijective_iff_injective_and_card codes).mpr
      ⟨inj,le_antisymm (Fintype.card_le_of_injective codes inj)
        (by simpa [ThreeBits] using bitsCard d)⟩).2
  obtain ⟨w,z,hz,hx⟩ := bitsField d x
  obtain ⟨i,rfl⟩ := sur w
  refine ⟨i.1,i.2.1,i.2.2,z / y i, div_ne_zero hz (hy i),?_⟩
  change valueUnit37 x = _
  rw [hx,he]
  field_simp [hy i]
#print axioms globalUnits37
#check globalUnits37
end
end FVLT.Curve37.Two
