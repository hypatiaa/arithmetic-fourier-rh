import FactorSearch
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace OracleAtoms

/-- The part of the input removed by the factorial stride. -/
def label (n y : ℕ) : ℕ := n.gcd y.factorial

theorem prime_dvd_label_iff {p : ℕ} (hp : p.Prime) (n y : ℕ) :
    p ∣ label n y ↔ p ∣ n ∧ p ≤ y := by
  rw [label, Nat.dvd_gcd_iff, hp.dvd_factorial]

theorem label_mul_probe (n y : ℕ) : label n y * FactorSearch.probe n y = n := by
  rw [label, FactorSearch.probe_eq, Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]

theorem label_coprime_probe {n : ℕ} (hn : Squarefree n) (y : ℕ) :
    (label n y).Coprime (FactorSearch.probe n y) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [label_mul_probe]

theorem label_probe_squarefree {n : ℕ} (hn : Squarefree n) (y : ℕ) :
    Squarefree (label n y) ∧ Squarefree (FactorSearch.probe n y) := by
  have h : Squarefree (label n y * FactorSearch.probe n y) := by rwa [label_mul_probe]
  exact ⟨h.of_mul_left, h.of_mul_right⟩

theorem prime_dvd_probe_iff {n p : ℕ} (hn : Squarefree n) (hp : p.Prime) (y : ℕ) :
    p ∣ FactorSearch.probe n y ↔ p ∣ n ∧ y < p := by
  have hproduct : p ∣ n ↔ p ∣ label n y ∨ p ∣ FactorSearch.probe n y := by
    calc
      p ∣ n ↔ p ∣ label n y * FactorSearch.probe n y :=
        Iff.of_eq (congrArg (p ∣ ·) (label_mul_probe n y).symm)
      _ ↔ _ := hp.dvd_mul
  constructor
  · intro hprobe
    have hpn := hproduct.mpr (Or.inr hprobe)
    refine ⟨hpn, lt_of_not_ge ?_⟩
    intro hpy
    have hlabel := (prime_dvd_label_iff hp n y).mpr ⟨hpn, hpy⟩
    have hgcd := Nat.dvd_gcd hlabel hprobe
    rw [(label_coprime_probe hn y).gcd_eq_one] at hgcd
    exact hp.ne_one (Nat.dvd_one.mp hgcd)
  · rintro ⟨hpn, hpy⟩
    exact (hproduct.mp hpn).resolve_left fun hlabel =>
      (not_le_of_gt hpy) ((prime_dvd_label_iff hp n y).mp hlabel).2

theorem moebius_label_probe {n : ℕ} (hn : Squarefree n) (y : ℕ) :
    ArithmeticFunction.moebius n =
      ArithmeticFunction.moebius (label n y) *
        ArithmeticFunction.moebius (FactorSearch.probe n y) := by
  calc
    ArithmeticFunction.moebius n =
        ArithmeticFunction.moebius (label n y * FactorSearch.probe n y) :=
      congrArg ArithmeticFunction.moebius (label_mul_probe n y).symm
    _ = _ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (label_coprime_probe hn y)

end OracleAtoms
