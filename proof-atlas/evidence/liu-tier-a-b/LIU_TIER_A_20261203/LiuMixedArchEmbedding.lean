import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped Matrix

namespace LiuTierA

/-- The conjugate embedding of a coefficient automorphism on an entry.
This is the left side of the mixed Gram matrix in Liu §23. -/
def conjugateEmbedding {F : Type*} [Field F] [StarRing F] (σ : F ≃+* F) (x : F) : F :=
  star (σ (star x))

/-- Applying an automorphism to a Gram determinant transports the metric and acts
on the two lists through conjugate coefficient embeddings. -/
theorem map_metric_gram_mixed_det
    {F I J : Type*} [Field F] [StarRing F]
    [Fintype I] [Fintype J] [DecidableEq J]
    (σ : F ≃+* F) (metric : Matrix I I F) (T : Matrix I J F) :
    σ (Tᴴ * metric * T).det =
      ((T.map (conjugateEmbedding σ))ᴴ * metric.map σ * T.map σ).det := by
  have hd := σ.toRingHom.map_det (Tᴴ * metric * T)
  change σ (Tᴴ * metric * T).det = ((Tᴴ * metric * T).map σ).det at hd
  have hleft : Tᴴ.map σ = (T.map (conjugateEmbedding σ))ᴴ := by
    ext i j
    change σ (star (T j i)) = star (star (σ (star (T j i))))
    exact (star_star _).symm
  rw [hd, Matrix.map_mul, Matrix.map_mul, hleft]

end LiuTierA

#print axioms LiuTierA.map_metric_gram_mixed_det
