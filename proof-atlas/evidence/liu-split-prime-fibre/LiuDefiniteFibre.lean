import LiuSplitPrimeFreeness
import LiuOrbitFibre
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Topology.Compactness.Compact

/-! Rational stabilizer freeness and the class comparison in Liu §§6, 8.2, 14.1. -/

noncomputable section

open scoped ENNReal

namespace LiuPetersson

/-- The compactness step of Lemma 6.1 and its local split-prime argument.
For the adelic application, the compact set is the product of the definite
infinite group and the conjugate of the integral finite level. -/
theorem compact_marked_stabilizer_eq_one {G Y : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace Y]
    (diag : G → Y) (hdiag : Topology.IsClosedEmbedding diag)
    (C : Set Y) (hC : IsCompact C) (S : Subgroup G)
    (hS : ∀ a ∈ S, diag a ∈ C) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : 2 < p)
    (localLift : S →* (Matrix ι ι ℤ_[p])ˣ) (hinj : Function.Injective localLift)
    (hred : ∀ a : S, ((PadicInt.toZMod : ℤ_[p] →+* ZMod p).mapMatrix
      (localLift a : Matrix ι ι ℤ_[p])) = 1) (a : S) : a = 1 := by
  have hfinite : (S : Set G).Finite :=
    (isCompact_iff_finite.mp (hdiag.isCompact_preimage hC)).subset hS
  let _ : Fintype S := hfinite.fintype
  obtain ⟨m, hm, hpow⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
  have hf : IsOfFinOrder (localLift a) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, hm, by rw [← map_pow, hpow, map_one]⟩
  apply hinj
  rw [map_one]
  exact principal_padic_matrix_unit_eq_one_of_finite_order hp (localLift a) (hred a) hf

/-- With distinct double-coset representatives and trivial marked
stabilizers, the middle-level comparison forces equal classes and trivial
rational Levi part. -/
theorem equal_class_and_identity_of_middle_level {H L D : Type*} [Group H] [Group L]
    (finitePart : H →* L) (J : Subgroup L) (rep : D → L)
    (hrep : Function.Injective (fun d ↦ DoubleCoset.doubleCoset (rep d) finitePart.range J))
    (hfree : ∀ d a, (rep d)⁻¹ * finitePart a * rep d ∈ J → a = 1)
    {d d' : D} {a : H} (h : (rep d)⁻¹ * finitePart a * rep d' ∈ J) : d = d' ∧ a = 1 := by
  let j := (rep d)⁻¹ * finitePart a * rep d'
  have hmem : rep d' ∈ DoubleCoset.doubleCoset (rep d) finitePart.range J := by
    apply DoubleCoset.mem_doubleCoset.mpr
    refine ⟨(finitePart a)⁻¹, ⟨a⁻¹, by rw [map_inv]⟩, j, h, ?_⟩
    dsimp [j]
    group
  have hd : d = d' := hrep (DoubleCoset.doubleCoset_eq_of_mem hmem).symm
  exact ⟨hd, hfree d a (by simpa only [← hd] using h)⟩

/-- The weight bound for an actual basis-image fibre once the middle
projection and the basis-fixer kernel are identified. The class and Levi
equalities are derived from the level comparison, not supplied as inputs. -/
theorem fibre_mass_of_middle_comparison {G H L D X : Type*}
    [Group G] [Group H] [Group L] [MulAction G X]
    (finitePart : H →* L) (J : Subgroup L) (rep : D → L)
    (hrep : Function.Injective (fun d ↦ DoubleCoset.doubleCoset (rep d) finitePart.range J))
    (hfree : ∀ d a, (rep d)⁻¹ * finitePart a * rep d ∈ J → a = 1)
    (U : Subgroup G) (fibre : Set G) (rightClass : G → D) (middle : G → G → H)
    (hcompare : ∀ g ∈ fibre, ∀ h ∈ fibre,
      (rep (rightClass g))⁻¹ * finitePart (middle g h) * rep (rightClass h) ∈ J)
    (hkernel : ∀ g ∈ fibre, ∀ h ∈ fibre,
      rightClass g = rightClass h → middle g h = 1 → g⁻¹ * h ∈ U)
    (β : X → ℝ≥0∞) (y : X) (hpartition : ∀ x, (∑' u : U, β (u.val⁻¹ • x)) = 1) :
    (∑' g : fibre, β (g.val⁻¹ • y)) ≤ 1 := by
  apply fibre_cutoff_mass_le_one U fibre β y _ hpartition
  intro g hg h hh
  obtain ⟨hc, hm⟩ := equal_class_and_identity_of_middle_level finitePart J rep hrep hfree
    (hcompare g hg h hh)
  exact hkernel g hg h hh hc hm

/-- For a fixed comparison class, a relative Bessel factorization and
pointwise basis fixation put the fibre in the basis-fixing unipotent orbit.
The only middle input here is membership at the definite level. -/
theorem fibre_mass_of_bessel_factorization {G H L D X : Type*}
    [Group G] [Group H] [Group L] [MulAction G X]
    (finitePart : H →* L) (levi : H →* G) (J : Subgroup L) (rep : D → L)
    (hrep : Function.Injective (fun d ↦ DoubleCoset.doubleCoset (rep d) finitePart.range J))
    (hfree : ∀ d a, (rep d)⁻¹ * finitePart a * rep d ∈ J → a = 1)
    (U fixBasis : Subgroup G) (fibre : Set G) (rightClass : G → D) (middle : G → G → H)
    (hcompare : ∀ g ∈ fibre, ∀ h ∈ fibre,
      (rep (rightClass g))⁻¹ * finitePart (middle g h) * rep (rightClass h) ∈ J)
    (hfactor : ∀ g ∈ fibre, ∀ h ∈ fibre, rightClass g = rightClass h →
      ∃ u ∈ U, g⁻¹ * h = u * levi (middle g h))
    (hfix : ∀ g ∈ fibre, ∀ h ∈ fibre, g⁻¹ * h ∈ fixBasis)
    (β : X → ℝ≥0∞) (y : X) (hpartition : ∀ x, (∑' u : ↥(U ⊓ fixBasis), β (u.val⁻¹ • x)) = 1) :
    (∑' g : fibre, β (g.val⁻¹ • y)) ≤ 1 := by
  apply fibre_mass_of_middle_comparison finitePart J rep hrep hfree (U ⊓ fixBasis)
    fibre rightClass middle hcompare _ β y hpartition
  intro g hg h hh hc hm
  obtain ⟨u, hu, heq⟩ := hfactor g hg h hh hc
  rw [hm, map_one, mul_one] at heq
  exact ⟨heq.symm ▸ hu, hfix g hg h hh⟩

end LiuPetersson

#print axioms LiuPetersson.compact_marked_stabilizer_eq_one
#print axioms LiuPetersson.equal_class_and_identity_of_middle_level
#print axioms LiuPetersson.fibre_mass_of_middle_comparison
#print axioms LiuPetersson.fibre_mass_of_bessel_factorization
