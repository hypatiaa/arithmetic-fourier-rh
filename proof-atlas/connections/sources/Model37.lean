import Identification37
namespace FVLT.Curve37
open OAI.NumberTheory.Transcendence.Modularity WeierstrassCurve
open IsLocalRing
noncomputable section
def curve (R : Type) [CommRing R] : WeierstrassCurve R := ⟨0,0,1,-1,0⟩

theorem curveMap {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) :
    (curve R).map i = curve S := by simp [curve,WeierstrassCurve.map]

theorem discr (R : Type) [CommRing R] : (curve R).Δ = 37 := by
  norm_num [curve,Δ,b₂,b₄,b₆,b₈]

theorem c4 (R : Type) [CommRing R] : (curve R).c₄ = 48 := by
  norm_num [curve,c₄,b₂,b₄]

theorem modelAt (q : Nat.Primes) : EC.IsModel (E.baseChange ℚ_[q]) (curve ℤ_[q]) := by
  refine ⟨⟨1,?_⟩,EC.economical_of_semistable _ ?_⟩
  · rw [one_smul,curveMap]
    exact curveMap (algebraMap ℚ ℚ_[q])
  · rw [discr,c4]
    have u : IsUnit ((37:ℤ_[q])*13 + 48*(-10)) := by
      rw [show (37:ℤ_[q])*13 + 48*(-10) = 1 by ring]; exact isUnit_one
    exact (isUnit_or_isUnit_of_isUnit_add u).imp (fun v => isUnit_of_mul_isUnit_left v)
      (fun v => isUnit_of_mul_isUnit_left v)

theorem toFinite (q : Nat.Primes) :
    EC.pair E q = EC.redPair (curve (ZMod q.val)) := by
  have : (E.baseChange ℚ_[q]).IsElliptic := by
    change (E.map (algebraMap ℚ ℚ_[q])).IsElliptic
    infer_instance
  unfold EC.pair
  rw [(modelAt q).localPair_eq,← EC.redPair_equiv _ (PadicInt.residueField (p:=q.val)),curveMap,curveMap]

local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
theorem bad37 : EC.redPair (curve (ZMod 37)) = (-1,0) := by
  have hd : (curve (ZMod 37)).Δ = 0 := by rw [discr]; decide
  have hc : (curve (ZMod 37)).c₄ ≠ 0 := by rw [c4]; decide
  have hn : ¬ (EC.tangentPoly (curve (ZMod 37))).Splits := by
    rw [EC.tangentPoly_splits _ hc]
    rintro ⟨r,hr⟩
    have ht : ∀ x : ZMod 37, 48*x^2-54 ≠ 0 := by decide +kernel
    apply ht r
    simp [EC.tangentPoly,c4] at hr
    norm_num [curve,b₂,b₄,b₆] at hr
    exact hr
  rw [EC.redPair,ite_eq_right (by simp [hd]),ite_eq_left hc,ite_eq_right hn]

#print axioms toFinite
#print axioms bad37
end
end FVLT.Curve37
