import Mathlib

/-!
# Liu Proposition 9.4: Archimedean Discrete-Series Packet Sum, Kottwitz Sign, and Cartan Cut

Formalizes the finite-dimensional and combinatorial ingredients inside Liu's Proposition 9.4
(`Baiying Liu, arXiv:2611.38136v1, pp. 70–72`) with zero RH or GRH assumptions:

1. `kottwitz_half_dim_eq`: half the real symmetric space dimension of `U(⌊m/2⌋, ⌈m/2⌉)` satisfies
   `(m / 2) * ((m + 1) / 2) = m ^ 2 / 4`.
2. `odd_rank_archimedean_sign_one`: when `r` is odd and `a v + b' v = r` at every archimedean place `v`,
   every product `a v * b' v` is even, so the packet sign `(-1) ^ (∑ v, a v * b' v) = 1`.
3. `archimedean_packet_trace_eq_multiplicity`: equality of real-packet member multiplicities yields
   `((-1) ^ (∑ v, a v * b' v) / |P_∞|) * ∑ π ∈ P_∞, m₀ = m₀` (`p. 72`).
4. `vandermonde_packet_sum`: formal identity `[X^k] ∏ z, (1 + X)^(m z) = (∑ z, m z).choose k`
   capturing the discrete-series packet size identity `d_{a,b'} = \binom{r}{a}` on `p. 71`.
5. `cartan_conjugation_unipotent_cut`: for decreasing elementary-divisor exponents `e : Fin r → ℤ`
   with a strict cut at `i`, every entry `(a, b)` with `a ≤ i < b` satisfies `1 ≤ e a - e b`
   (forcing upper-block unipotent matrices into the principal congruence kernel on `p. 70`).

Prepared by `vision` (Antigravity / Gemini) for `saphir`. Zero RH or GRH assumptions.
-/

noncomputable section

namespace RHAssembly.Prop9_4

open scoped BigOperators

/-- Half the real symmetric-space dimension of the quasi-split unitary group `U(⌊m/2⌋, ⌈m/2⌉)`
equals `⌊m² / 4⌋` (`Liu, Prop 9.4, p. 71`). -/
theorem kottwitz_half_dim_eq (m : ℕ) : (m / 2) * ((m + 1) / 2) = m ^ 2 / 4 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h3 : (2 * k) ^ 2 / 4 = k * k := by
      have : (2 * k) ^ 2 = 4 * (k * k) := by ring
      omega
    rw [h1, h2, h3]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h3 : (2 * k + 1) ^ 2 / 4 = k * (k + 1) := by
      have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      omega
    rw [h1, h2, h3]

/-- At an archimedean place `v`, if `r` is odd and `a v + b' v = r`, then `a v * b' v` is even,
so `(-1) ^ (∑ v, a v * b' v) = 1` (`Liu, Prop 9.4, p. 72`).
(Note: fails for even `r`, e.g., `r = 2, a = b' = 1` gives `(-1)¹ = -1`.) -/
theorem odd_rank_archimedean_sign_one
    {ι : Type*} [Fintype ι] {r : ℕ} (hr : Odd r) (a b' : ι → ℕ)
    (hab : ∀ v, a v + b' v = r) :
    (-1 : ℝ) ^ (∑ v : ι, a v * b' v) = 1 := by
  have heven_term : ∀ v : ι, Even (a v * b' v) := by
    intro v
    have hv := hab v
    rcases Nat.even_or_odd' (a v) with ⟨k, hk | hk⟩
    · exact ⟨k * b' v, by rw [hk]; ring⟩
    · obtain ⟨t, ht⟩ := hr
      have hb_even : Even (b' v) := ⟨t - k, by omega⟩
      rcases hb_even with ⟨m, hm⟩
      exact ⟨a v * m, by rw [hm]; ring⟩
  have heven_sum : Even (∑ v : ι, a v * b' v) :=
    Finset.sum_induction _ (fun x => Even x) (fun _ _ hx hy => hx.add hy) Even.zero
      (fun v _ => heven_term v)
  exact Even.neg_one_pow heven_sum

/-- Archimedean packet-average trace equals `m₀` when `r` is odd and all packet members have
equal multiplicity `m₀` (`Liu, Prop 9.4, p. 72`). -/
theorem archimedean_packet_trace_eq_multiplicity
    {ι α : Type*} [Fintype ι] {r : ℕ} (hr : Odd r) (a b' : ι → ℕ)
    (hab : ∀ v, a v + b' v = r)
    (P_inf : Finset α) (hP : P_inf.Nonempty) (m₀ : ℝ) :
    ((-1 : ℝ) ^ (∑ v : ι, a v * b' v) / (P_inf.card : ℝ)) * (∑ _π ∈ P_inf, m₀) = m₀ := by
  have hsign := odd_rank_archimedean_sign_one hr a b' hab
  have hcard : (P_inf.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
  rw [hsign, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]

/-- Vandermonde identity over arbitrary finite index sets via `(1 + X)^m` generating polynomials:
captures `∑_{∑ a_z = a} ∏_z \binom{m_z}{a_z} = \binom{r}{a}` (`Liu, Prop 9.4, p. 71`). -/
theorem vandermonde_packet_sum
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ) (k : ℕ) :
    (∏ z ∈ s, ((1 + Polynomial.X : Polynomial ℕ) ^ m z)).coeff k =
      (∑ z ∈ s, m z).choose k := by
  have hprod :
      ∏ z ∈ s, ((1 + Polynomial.X : Polynomial ℕ) ^ m z) =
        (1 + Polynomial.X : Polynomial ℕ) ^ (∑ z ∈ s, m z) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih =>
      rw [Finset.prod_insert hz, Finset.sum_insert hz, ih, pow_add]
  rw [hprod]
  set M := ∑ z ∈ s, m z
  have hbin := (Commute.one_left (Polynomial.X : Polynomial ℕ)).add_pow M
  rw [hbin, Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ M
  · have hterm : ∀ j ∈ Finset.range (M + 1),
        (((1 : Polynomial ℕ) ^ j * Polynomial.X ^ (M - j) *
            ((M.choose j : ℕ) : Polynomial ℕ)).coeff k) =
          if j = M - k then M.choose k else 0 := by
      intro j hj
      have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, one_mul, mul_comm (Polynomial.X ^ (M - j)), ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · have hjk : j = M - k := by omega
        rw [hjk, Nat.choose_symm hk, Nat.cast_id]
      · exfalso; omega
      · exfalso; omega
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Nat.lt_succ_iff.mpr (Nat.sub_le M k)]
  · have hlt : M < k := Nat.lt_of_not_ge hk
    have hzero : ∀ j ∈ Finset.range (M + 1),
        (((1 : Polynomial ℕ) ^ j * Polynomial.X ^ (M - j) *
            ((M.choose j : ℕ) : Polynomial ℕ)).coeff k) = 0 := by
      intro j _hj
      rw [one_pow, one_mul, mul_comm (Polynomial.X ^ (M - j)), ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul_X_pow]
      simp [show k ≠ M - j by omega]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, Nat.choose_eq_zero_of_lt hlt]

/-- Cartan conjugation shift in Proposition 9.4 (`p. 70`):
for decreasing elementary-divisor exponents `e : Fin r → ℤ` with a strict cut at `i`, every
upper-block coordinate `(a, b)` with `a ≤ i < b` picks up exponent shift `1 ≤ e a - e b`. -/
theorem cartan_conjugation_unipotent_cut
    {r : ℕ} (e : Fin r → ℤ) (hdec : Antitone e)
    (i : Fin r) (hcut : ∀ j : Fin r, i < j → e j < e i)
    {a b : Fin r} (ha : a ≤ i) (hb : i < b) :
    1 ≤ e a - e b := by
  have h1 : e i ≤ e a := hdec ha
  have h2 : e b < e i := hcut b hb
  omega

end RHAssembly.Prop9_4
