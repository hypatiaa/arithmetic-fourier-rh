import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.Tactic

/-! Coordinate readout for Liu's rational Witt form and glued class basis
from §§8.1 and 14.1. The inner product is linear in its second variable. -/

noncomputable section

open scoped BigOperators

namespace LiuWitt

@[ext] structure Coordinates (E I K : Type*) where
  top : I → E
  middle : K → E
  z : E
  dual : I → E

variable {E I K : Type*} [Field E] [StarRing E] [Fintype I] [Fintype K]

/-- The rational Gram form with unit hyperbolic pairings, identity on `X₀`,
and norm `-N` on `z`. The dual coordinates use the matching pair labels. -/
def pairing (N : E) (u v : Coordinates E I K) : E :=
  (∑ i, (star (u.top i) * v.dual i + star (u.dual i) * v.top i)) +
    (∑ k, star (u.middle k) * v.middle k) - N * star u.z * v.z

def topVector [DecidableEq I] (i : I) : Coordinates E I K where
  top j := if j = i then 1 else 0
  middle := 0
  z := 0
  dual := 0

def zVector : Coordinates E I K where
  top := 0
  middle := 0
  z := 1
  dual := 0

@[simp] theorem pairing_topVector [DecidableEq I] (N : E) (i : I)
    (v : Coordinates E I K) : pairing N (topVector i) v = v.dual i := by
  simp [pairing, topVector, apply_ite]

@[simp] theorem pairing_zVector (N : E) (v : Coordinates E I K) :
    pairing N zVector v = -N * v.z := by
  simp [pairing, zVector]

section Glue

variable [DecidableEq K]

/-- Replace the marked middle column by `x₀ / bar π + z / N` and apply the
finite class change on `X₀`. All hyperbolic coordinates are untouched. -/
def decode (π : E) (c : (K → E) ≃ₗ[E] (K → E)) (k₀ : K)
    (v : Coordinates E I K) : Coordinates E I K :=
  { v with
    middle := c (Function.update v.middle k₀ (v.middle k₀ / star π))
    z := v.z + v.middle k₀ / (π * star π) }

/-- Convert rational Witt coordinates to the glued class coordinates.
The last entry is Liu's covector `ℓ_c`, with the class change inverted. -/
def encode (π : E) (c : (K → E) ≃ₗ[E] (K → E)) (k₀ : K)
    (v : Coordinates E I K) : Coordinates E I K :=
  let a := c.symm v.middle
  { v with
    middle := Function.update a k₀ (star π * a k₀)
    z := v.z - a k₀ / π }

omit [Fintype I] [Fintype K] in
theorem decode_encode (π : E) (hπ : π ≠ 0) (c : (K → E) ≃ₗ[E] (K → E))
    (k₀ : K) (v : Coordinates E I K) : decode π c k₀ (encode π c k₀ v) = v := by
  have hbar : star π ≠ 0 := by simpa using hπ
  apply Coordinates.ext
  · rfl
  · change c (Function.update (Function.update (c.symm v.middle) k₀
        (star π * c.symm v.middle k₀)) k₀
        ((Function.update (c.symm v.middle) k₀ (star π * c.symm v.middle k₀)) k₀ / star π)) = _
    simp [hbar]
  · simp only [decode, encode, Function.update_self]
    field_simp
    ring
  · rfl

omit [Fintype I] [Fintype K] in
theorem encode_decode (π : E) (hπ : π ≠ 0) (c : (K → E) ≃ₗ[E] (K → E))
    (k₀ : K) (v : Coordinates E I K) : encode π c k₀ (decode π c k₀ v) = v := by
  have hbar : star π ≠ 0 := by simpa using hπ
  apply Coordinates.ext
  · rfl
  · simp [encode, decode]
    field_simp
  · simp only [encode, decode, LinearEquiv.symm_apply_apply, Function.update_self]
    field_simp
    ring
  · rfl

/-- The `z` row in glued coordinates reads `-a₀ - N t`, in agreement with
Liu's middle Gram block `[[0,-1],[-1,-N]]`. -/
theorem pairing_zVector_decode (π : E) (hπ : π ≠ 0)
    (c : (K → E) ≃ₗ[E] (K → E)) (k₀ : K) (v : Coordinates E I K) :
    pairing (π * star π) zVector (decode π c k₀ v) =
      -(v.middle k₀) - (π * star π) * v.z := by
  have hbar : star π ≠ 0 := by simpa using hπ
  rw [pairing_zVector]
  change -(π * star π) * (v.z + v.middle k₀ / (π * star π)) = _
  field_simp
  ring

/-- Vanishing marked pairings kill the rational dual and `z` coordinates.
The raw glued `z` entry is related to the distinguished middle entry. -/
theorem rational_readout_of_glued_annihilation [DecidableEq I]
    (π : E) (hπ : π ≠ 0) (c : (K → E) ≃ₗ[E] (K → E)) (k₀ : K)
    (v : Coordinates E I K)
    (htop : ∀ i, pairing (π * star π) (topVector i) (decode π c k₀ v) = 0)
    (hz : pairing (π * star π) zVector (decode π c k₀ v) = 0) :
    (decode π c k₀ v).dual = 0 ∧ (decode π c k₀ v).z = 0 ∧
      v.middle k₀ = -(π * star π) * v.z := by
  have hbar : star π ≠ 0 := by simpa using hπ
  refine ⟨funext (fun i ↦ (pairing_topVector _ i _).symm.trans (htop i)), ?_, ?_⟩
  · rw [pairing_zVector] at hz
    exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (mul_ne_zero hπ hbar))
  · rw [pairing_zVector_decode π hπ] at hz
    linear_combination -hz

end Glue

def difference (w f : Coordinates E I K) : Coordinates E I K :=
  ⟨w.top - f.top, w.middle - f.middle, w.z - f.z, w.dual - f.dual⟩

/-- The actual transporter column difference, encoded in the glued class
basis, has zero rational dual and `z` coordinates by the marked equalities. -/
theorem column_readout_in_class_basis [DecidableEq I] [DecidableEq K]
    (π : E) (hπ : π ≠ 0) (c : (K → E) ≃ₗ[E] (K → E)) (k₀ : K)
    (w f : Coordinates E I K)
    (htop : ∀ i, pairing (π * star π) (topVector i) w =
      pairing (π * star π) (topVector i) f)
    (hz : pairing (π * star π) zVector w = pairing (π * star π) zVector f) :
    let raw := encode π c k₀ (difference w f)
    (difference w f).dual = 0 ∧ (difference w f).z = 0 ∧
      raw.middle k₀ = -(π * star π) * raw.z := by
  have ht (i : I) : pairing (π * star π) (topVector i) (difference w f) = 0 := by
    simp only [pairing_topVector] at htop ⊢
    exact sub_eq_zero.mpr (htop i)
  have hz' : pairing (π * star π) zVector (difference w f) = 0 := by
    simp only [pairing_zVector] at hz ⊢
    change -(π * star π) * (w.z - f.z) = 0
    rw [mul_sub, hz, sub_self]
  simpa only [decode_encode π hπ] using
    rational_readout_of_glued_annihilation π hπ c k₀ (encode π c k₀ (difference w f))
      (fun i ↦ by simpa only [decode_encode π hπ] using ht i)
      (by simpa only [decode_encode π hπ] using hz')

/-- At a complex place preserving conjugation, the identity Gram block is
definite. Norm preservation eliminates `X₀` once the dual and `z` readouts agree. -/
theorem middle_eq_zero_of_preserved_norm
    (σ : E →+* ℂ) (hσ : ∀ a, σ (star a) = star (σ a))
    (N : E) (w f : Coordinates E I K)
    (hfd : f.dual = 0) (hfm : f.middle = 0)
    (hwd : w.dual = f.dual) (hwz : w.z = f.z)
    (hnorm : pairing N w w = pairing N f f) : w.middle = 0 := by
  have hmid : (∑ k, star (w.middle k) * w.middle k) = 0 := by
    simp [pairing, hwd, hfd, hfm, hwz] at hnorm
    exact hnorm
  have hmap := congrArg σ hmid
  simp only [map_zero, map_sum, map_mul, hσ] at hmap
  have hreal (a : ℂ) : (star a * a).re = Complex.normSq a := by
    simp [Complex.mul_re, Complex.normSq_apply]
  have hsum := congrArg Complex.re hmap
  simp only [Complex.re_sum, Complex.zero_re, hreal] at hsum
  ext k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ Complex.normSq_nonneg (σ (w.middle k)))).mp hsum k (Finset.mem_univ k)
  simpa using σ.injective (show σ (w.middle k) = σ 0 by simpa using hk)

/-- For a marked source column, the entire residual lies in the isotropic
top span. The top covectors still need Liu's descending size argument. -/
theorem column_difference_in_top [DecidableEq I]
    (N : E) (hN : N ≠ 0)
    (σ : E →+* ℂ) (hσ : ∀ a, σ (star a) = star (σ a))
    (w f : Coordinates E I K) (hfd : f.dual = 0) (hfm : f.middle = 0)
    (htop : ∀ i, pairing N (topVector i) w = pairing N (topVector i) f)
    (hz : pairing N zVector w = pairing N zVector f)
    (hnorm : pairing N w w = pairing N f f) :
    (difference w f).dual = 0 ∧ (difference w f).z = 0 ∧ (difference w f).middle = 0 := by
  simp only [pairing_topVector] at htop
  simp only [pairing_zVector] at hz
  have hwd : w.dual = f.dual := funext htop
  have hwz : w.z = f.z := mul_left_cancel₀ (neg_ne_zero.mpr hN) hz
  have hm := middle_eq_zero_of_preserved_norm σ hσ N w f hfd hfm hwd hwz hnorm
  exact ⟨sub_eq_zero.mpr hwd, sub_eq_zero.mpr hwz, sub_eq_zero.mpr (hm.trans hfm.symm)⟩

/-- The marked-column elimination over a CM number field uses its canonical
conjugation and does not require an extra positivity or embedding hypothesis. -/
theorem column_difference_in_top_cm {F : Type*} [Field F] [NumberField F]
    [NumberField.IsCMField F] [DecidableEq I]
    (N : F) (hN : N ≠ 0)
    (w f : Coordinates F I K) (hfd : f.dual = 0) (hfm : f.middle = 0)
    (htop : ∀ i, pairing N (topVector i) w = pairing N (topVector i) f)
    (hz : pairing N zVector w = pairing N zVector f)
    (hnorm : pairing N w w = pairing N f f) :
    (difference w f).dual = 0 ∧ (difference w f).z = 0 ∧ (difference w f).middle = 0 := by
  let σ : F →+* ℂ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom
  exact column_difference_in_top N hN σ
    (NumberField.IsCMField.complexEmbedding_complexConj F σ) w f hfd hfm htop hz hnorm

end LiuWitt

#print axioms LiuWitt.decode_encode
#print axioms LiuWitt.encode_decode
#print axioms LiuWitt.pairing_zVector_decode
#print axioms LiuWitt.rational_readout_of_glued_annihilation
#print axioms LiuWitt.column_readout_in_class_basis
#print axioms LiuWitt.middle_eq_zero_of_preserved_norm
#print axioms LiuWitt.column_difference_in_top
#print axioms LiuWitt.column_difference_in_top_cm
