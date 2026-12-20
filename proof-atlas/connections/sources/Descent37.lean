import Kummer37
namespace FVLT.Curve37
noncomputable section
variable {S A : Type*} [AddCommGroup S] [AddCommGroup A]

theorem descentCount {p : ℕ} (hp : 0 < p) (δ : E.Point →+ S) (π : S →+ A)
    (hk : ∀ Q, δ Q = 0 ↔ ∃ R, Q = p • R) (he : π.ker = δ.range) :
    Nat.card S = Nat.card π.range * p := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange π).toEquiv,he,kummerCount hp δ hk]

theorem squareDivides {p : ℕ} (hp : 0 < p) (δ : E.Point →+ S) (π : S →+ A)
    (hk : ∀ Q, δ Q = 0 ↔ ∃ R, Q = p • R) (he : π.ker = δ.range)
    {x : A} (hx : x ∈ π.range) (ho : addOrderOf x = p) : p^2 ∣ Nat.card S := by
  have h : p ∣ Nat.card π.range := by
    rw [← ho]
    exact π.range.addOrderOf_dvd_natCard hx
  rw [descentCount hp δ π hk he,pow_two]
  exact Nat.mul_dvd_mul h (dvd_refl p)

theorem noSmallDescent [Finite S] {p : ℕ} (hp : 0 < p) (δ : E.Point →+ S) (π : S →+ A)
    (hk : ∀ Q, δ Q = 0 ↔ ∃ R, Q = p • R) (he : π.ker = δ.range)
    (hs : ∀ x, p • x = 0 → x ∈ π.range) (bound : Nat.card S < p^2)
    (x : A) (ho : addOrderOf x = p) : False := by
  have hx := hs x (by rw [← ho]; exact addOrderOf_nsmul_eq_zero x)
  exact (not_le_of_gt bound) (Nat.le_of_dvd Nat.card_pos (squareDivides hp δ π hk he hx ho))

#print axioms noSmallDescent
end
end FVLT.Curve37
