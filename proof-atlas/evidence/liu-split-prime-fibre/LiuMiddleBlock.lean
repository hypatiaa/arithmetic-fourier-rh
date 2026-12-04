import Mathlib.Data.Matrix.Block

/-! The middle diagonal block in Liu §§8.2 and 14.1. The index `M`
stands for the entire glued block `X₀ ⊕ Ez`. -/

namespace LiuMiddleBlock

variable {A M D R S : Type*}

abbrev ThreeBlock (A M D R : Type*) := Matrix (A ⊕ (M ⊕ D)) (A ⊕ (M ⊕ D)) R

def middleIndex (i : M) : A ⊕ (M ⊕ D) := .inr (.inl i)

/-- Retain every row and column of the glued middle block. -/
def middle (X : ThreeBlock A M D R) : Matrix M M R :=
  X.submatrix middleIndex middleIndex

/-- The three strictly lower blocks vanish. -/
def Upper [Zero R] (X : ThreeBlock A M D R) : Prop :=
  (∀ i : M, ∀ j : A, X (middleIndex i) (.inl j) = 0) ∧
  (∀ i : D, ∀ j : A, X (.inr (.inr i)) (.inl j) = 0) ∧
  (∀ i : D, ∀ j : M, X (.inr (.inr i)) (middleIndex j) = 0)

section Semiring

variable [Semiring R]

@[simp] theorem middle_one [DecidableEq A] [DecidableEq M] [DecidableEq D] :
    middle (1 : ThreeBlock A M D R) = 1 := by
  ext i j
  simp [middle, Matrix.one_apply, middleIndex]

section Multiplication

variable [Fintype A] [Fintype M] [Fintype D]

theorem upper_mul {X Y : ThreeBlock A M D R} (hX : Upper X) (hY : Upper Y) :
    Upper (X * Y) := by
  obtain ⟨hXMA, hXDA, hXDM⟩ := hX
  obtain ⟨hYMA, hYDA, hYDM⟩ := hY
  simp only [middleIndex] at hXMA hXDM hYMA hYDM
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, hXMA, hYMA, hYDA, middleIndex]
  · intro i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, hXDA, hXDM, hYDA]
  · intro i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, hXDA, hXDM, hYDM, middleIndex]

/-- Only the left middle–top and right bottom–middle vanishings are
needed for the middle diagonal block of a product. -/
theorem middle_mul {X Y : ThreeBlock A M D R}
    (hX : ∀ i : M, ∀ j : A, X (middleIndex i) (.inl j) = 0)
    (hY : ∀ i : D, ∀ j : M, Y (.inr (.inr i)) (middleIndex j) = 0) :
    middle (X * Y) = middle X * middle Y := by
  simp only [middleIndex] at hX hY
  ext i j
  simp [middle, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type, hX, hY,
    middleIndex]

theorem middle_mul_of_upper {X Y : ThreeBlock A M D R} (hX : Upper X) (hY : Upper Y) :
    middle (X * Y) = middle X * middle Y :=
  middle_mul hX.1 hY.2.2

variable [DecidableEq M]

/-- A Bessel unipotent with identity middle block leaves the Levi block
unchanged in their product. -/
theorem middle_bessel_mul {U L : ThreeBlock A M D R}
    (hU : Upper U) (hL : Upper L) (hUmid : middle U = 1) :
    middle (U * L) = middle L := by
  rw [middle_mul_of_upper hU hL, hUmid, one_mul]

variable [DecidableEq A] [DecidableEq D]

/-- Applying the projection to both the element and its inverse preserves
the two inverse identities. -/
theorem middle_inverse {X Y : ThreeBlock A M D R} (hX : Upper X) (hY : Upper Y)
    (hXY : X * Y = 1) (hYX : Y * X = 1) :
    middle X * middle Y = 1 ∧ middle Y * middle X = 1 := by
  rw [← middle_mul_of_upper hX hY, ← middle_mul_of_upper hY hX, hXY, hYX, middle_one]
  exact ⟨rfl, rfl⟩

/-- In an upper-triangular basis chart, conjugation of a matrix with identity
middle block still has identity middle block. -/
theorem middle_conj_eq_one {C U Cinv : ThreeBlock A M D R}
    (hC : Upper C) (hU : Upper U) (hCinv : Upper Cinv)
    (hUmid : middle U = 1) (hCCinv : C * Cinv = 1) :
    middle (C * U * Cinv) = 1 := by
  rw [middle_mul_of_upper (upper_mul hC hU) hCinv,
    middle_mul_of_upper hC hU, hUmid, mul_one, ← middle_mul_of_upper hC hCinv,
    hCCinv, middle_one]

end Multiplication

variable [DecidableEq A] [DecidableEq D]

/-- Extend a middle block by the identity on both outer blocks. -/
def embed (B : Matrix M M R) : ThreeBlock A M D R :=
  Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks B 0 0 1)

@[simp] theorem middle_embed (B : Matrix M M R) :
    middle (embed B : ThreeBlock A M D R) = B := by
  ext i j
  rfl

theorem upper_embed (B : Matrix M M R) :
    Upper (embed B : ThreeBlock A M D R) := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem embed_mul [Fintype A] [Fintype M] [Fintype D] (B C : Matrix M M R) :
    (embed B : ThreeBlock A M D R) * embed C = embed (B * C) := by
  simp [embed, Matrix.fromBlocks_multiply]

@[simp] theorem embed_one [DecidableEq M] :
    embed (1 : Matrix M M R) = (1 : ThreeBlock A M D R) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [embed, Matrix.one_apply, Matrix.fromBlocks]

variable [Semiring S]

omit [DecidableEq A] [DecidableEq D] in
@[simp] theorem middle_map (f : R →+* S) (X : ThreeBlock A M D R) :
    middle (X.map f) = (middle X).map f := rfl

@[simp] theorem embed_map (f : R →+* S) (B : Matrix M M R) :
    (embed B : ThreeBlock A M D R).map f = embed (B.map f) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [embed, Matrix.one_apply, Matrix.fromBlocks, Matrix.map_apply]

/-- Identity reduction on every entry projects to identity reduction on the
entire middle block. -/
theorem middle_reduces_to_one [DecidableEq M] (f : R →+* S) {X : ThreeBlock A M D R}
    (hX : X.map f = 1) : (middle X).map f = 1 := by
  rw [← middle_map, hX, middle_one]

/-- The embedded Levi part also reduces to the identity. -/
theorem embed_middle_reduces_to_one [DecidableEq M] (f : R →+* S) {X : ThreeBlock A M D R}
    (hX : X.map f = 1) : (embed (middle X) : ThreeBlock A M D R).map f = 1 := by
  rw [embed_map, middle_reduces_to_one f hX, embed_one]

/-- Projecting and re-embedding an integral representative gives an integral
representative of the extracted Levi part over the larger ring. -/
theorem embed_middle_lift (f : R →+* S) {X : ThreeBlock A M D S} {XI : ThreeBlock A M D R}
    (hXI : XI.map f = X) : (embed (middle XI) : ThreeBlock A M D R).map f = embed (middle X) := by
  rw [embed_map, ← middle_map, hXI]

/-- A principal-level element and its inverse give a principal-level
embedded middle block and its inverse over the same coefficient ring. -/
theorem embedded_principal_inverse [Fintype A] [Fintype M] [Fintype D] [DecidableEq M]
    (f : R →+* S) {X Y : ThreeBlock A M D R}
    (hX : Upper X) (hY : Upper Y) (hXY : X * Y = 1) (hYX : Y * X = 1)
    (hXred : X.map f = 1) (hYred : Y.map f = 1) :
    (embed (middle X) * embed (middle Y) : ThreeBlock A M D R) = 1 ∧
      (embed (middle Y) * embed (middle X) : ThreeBlock A M D R) = 1 ∧
      (embed (middle X) : ThreeBlock A M D R).map f = 1 ∧
      (embed (middle Y) : ThreeBlock A M D R).map f = 1 := by
  obtain ⟨hXYmid, hYXmid⟩ := middle_inverse hX hY hXY hYX
  exact ⟨by rw [embed_mul, hXYmid, embed_one], by rw [embed_mul, hYXmid, embed_one],
    embed_middle_reduces_to_one f hXred, embed_middle_reduces_to_one f hYred⟩

end Semiring

end LiuMiddleBlock
