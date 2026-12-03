import LiuWittReadout

/-! The distinguished covector extracted from the glued Levi block in
Liu §§8.2, 13.2.2, and 16.1. -/

noncomputable section

namespace LiuWitt

variable {E I K : Type*} [Field E] [StarRing E] [DecidableEq K]

/-- Act on the definite coordinates of the rational middle space and fix
the rational (z) coordinate and the hyperbolic coordinates. -/
def actOnDefinite (h : (K → E) →ₗ[E] (K → E))
    (v : Coordinates E I K) : Coordinates E I K :=
  { v with middle := h v.middle }

/-- The finite Levi has already been conjugated by the two class
representatives on the definite block. Its remaining basis change is the
glue, so the class maps in `decode` and `encode` are the identity. -/
def gluedLevi (π : E) (k₀ : K) (h : (K → E) →ₗ[E] (K → E))
    (v : Coordinates E I K) : Coordinates E I K :=
  encode π (LinearEquiv.refl E (K → E)) k₀
    (actOnDefinite h (decode π (LinearEquiv.refl E (K → E)) k₀ v))

/-- The extra raw `z` entry equals the negative distinguished row of
`h - 1`, applied after the marked definite input is divided by `bar π`,
and divided by `π`. -/
theorem gluedLevi_z_sub (π : E) (hπ : π ≠ 0) (k₀ : K)
    (h : (K → E) →ₗ[E] (K → E)) (v : Coordinates E I K) :
    let x := Function.update v.middle k₀ (v.middle k₀ / star π)
    (gluedLevi π k₀ h v).z - v.z = -((h x) k₀ - x k₀) / π := by
  let c := LinearEquiv.refl E (K → E)
  have hv := congrArg (fun w : Coordinates E I K ↦ w.z) (encode_decode π hπ c k₀ v)
  change (decode π c k₀ v).z -
    (decode π c k₀ v).middle k₀ / π = v.z at hv
  change (decode π c k₀ v).z - (h (decode π c k₀ v).middle) k₀ / π -
    v.z = -((h (decode π c k₀ v).middle) k₀ - (decode π c k₀ v).middle k₀) / π
  rw [← hv]
  simp only [div_eq_mul_inv]
  ring

/-- The isolated glued-row identity can produce its own integral
representative: if the raw z defect is integral, the definite covector
defect is minus `π` times that integral element. -/
theorem exists_dvd_covector_of_integral_glued_z
    {R : Type*} [CommRing R] (ι : R →+* E)
    (p b : R) (hp : ι p ≠ 0) (hb : ι b = star (ι p))
    (k₀ : K) (h : (K → E) →ₗ[E] (K → E)) (x : K → R)
    (hz : ∀ v : Coordinates R I K, ∃ q : R,
      ι q = (gluedLevi (ι p) k₀ h
        ⟨fun i ↦ ι (v.top i), fun j ↦ ι (v.middle j), ι v.z,
          fun i ↦ ι (v.dual i)⟩).z - ι v.z) :
    ∃ a : R, p ∣ a ∧ ι a = (h (fun j ↦ ι (x j))) k₀ - ι (x k₀) := by
  let v : Coordinates R I K := ⟨0, Function.update x k₀ (b * x k₀), 0, 0⟩
  let w : Coordinates E I K :=
    ⟨fun i ↦ ι (v.top i), fun j ↦ ι (v.middle j), ι v.z, fun i ↦ ι (v.dual i)⟩
  obtain ⟨q, hq⟩ := hz v
  change ι q = (gluedLevi (ι p) k₀ h w).z - w.z at hq
  have hbar : star (ι p) ≠ 0 := by simpa using hp
  have hx : Function.update w.middle k₀ (w.middle k₀ / star (ι p)) =
      fun j ↦ ι (x j) := by
    funext j
    by_cases hj : j = k₀
    · subst j
      simp [w, v, hb, hbar]
    · simp [w, v, hj]
  rw [gluedLevi_z_sub (ι p) hp, hx] at hq
  have hq' := (eq_div_iff hp).mp hq
  refine ⟨p * -q, ⟨-q, rfl⟩, ?_⟩
  rw [map_mul, map_neg, mul_comm (ι p), neg_mul, hq', neg_neg]

end LiuWitt

#print axioms LiuWitt.gluedLevi_z_sub
#print axioms LiuWitt.exists_dvd_covector_of_integral_glued_z
