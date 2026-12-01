import OracleAtoms
import Mathlib.Order.Interval.Finset.Nat

namespace PrimeOrder
open Finset

/-- An order larger than half the upper cutoff has only one possible shell. -/
theorem shell_eq_of_large_probe {X n y p : ℕ} (hn : n ∈ Ioc (X/2) X)
    (hp : X/2 < p) (h : FactorSearch.probe n y = p) : n = p := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  have hprod := OracleAtoms.label_mul_probe n y
  rw [h] at hprod
  have h1 : OracleAtoms.label n y = 1 := by
    by_cases hz : OracleAtoms.label n y = 0
    · simp [hz] at hprod; omega
    · by_contra hc
      have h2 : 2 ≤ OracleAtoms.label n y := by omega
      have hm := Nat.mul_le_mul_right p h2
      omega
  simpa [h1] using hprod.symm

/-- Each prime in the band above y and coprime to 6 contributes an entire
singleton order fibre of signed mass -1, even after grouping all equal orders. -/
theorem prime_fibre_sum {X p y : ℕ} (hp : p.Prime) (hpy : y < p)
    (hband : p ∈ Ioc (X/2) X) (hc : p.Coprime 6) :
    ∑ n ∈ (Ioc (X/2) X).filter (fun n => n.Coprime 6 ∧ FactorSearch.probe n y = p),
      ArithmeticFunction.moebius n = -1 := by
  have he : FactorSearch.probe p y = p :=
    (FactorSearch.full_order_iff hp.two_le y).mpr (by simpa [hp.minFac_eq] using hpy)
  have hs : (Ioc (X/2) X).filter (fun n => n.Coprime 6 ∧ FactorSearch.probe n y = p) = {p} := by
    ext n
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hn, _, h⟩
      exact shell_eq_of_large_probe hn (mem_Ioc.mp hband).1 h
    · rintro rfl
      exact ⟨hband, hc, he⟩
  rw [hs, sum_singleton, ArithmeticFunction.moebius_apply_prime hp]

end PrimeOrder
