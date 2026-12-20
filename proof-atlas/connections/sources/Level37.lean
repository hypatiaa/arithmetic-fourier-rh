import MellinDerivative37
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
import OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof
namespace FVLT.Curve37
open OAI.NumberTheory OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.Modularity
noncomputable section
set_option maxHeartbeats 1600000

def LocalLaw : Prop := ∀ q : Nat.Primes, EC.pair E q =
  (trace q.val, if q.val = 37 then 0 else (q.val:ℤ))

def DataMatch (A : Atlas) : Prop :=
  ∀ q : Nat.Primes, A.trace q = trace q.val ∧ (A.good q ↔ q.val ≠ 37)

theorem recover (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q) :
    (∀ q, EC.pair E q = (A.trace q,A.det q)) ∧ (∀ n, E.LFunction n = A.coeff n) := by
  -- Adapted from OpenAI/math WeakBSD.lean, private atlas_coeff (Apache-2.0).
  have hpair (q : Nat.Primes) : EC.pair E q = (A.trace q, A.det q) := by
    have h := hp q
    rw [EC.localPolynomial_eq, Atlas.poly] at h
    have ht := congrArg (fun f : Polynomial ℤ => f.coeff 1) h
    have hd := congrArg (fun f : Polynomial ℤ => f.coeff 2) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at ht hd
    exact Prod.ext (by simpa [EC.pair] using ht) (by simpa [EC.pair] using hd)
  refine ⟨hpair,fun n => ?_⟩
  have he : (⟨A.coeff, A.coeff_zero⟩ : ArithmeticFunction ℤ) = euler A.trace A.det := by
    refine (eq_euler_iff ..).2 ⟨A.coeff_one, ?_⟩
    intro q m
    simp only [ArithmeticFunction.coe_mk, A.coeff_rec q m, mul_ite, mul_zero, sub_add_cancel]
  rw [EC.LFunction_eq]
  simp only [hpair]
  exact congrArg (fun f : ArithmeticFunction ℤ => f n) he.symm

theorem matchData (A : Atlas) (h : LocalLaw)
    (hp : ∀ q, EC.pair E q = (A.trace q,A.det q)) : DataMatch A := by
  intro q
  have j := (hp q).symm.trans (h q)
  have hq : (q.val:ℤ) ≠ 0 := by exact_mod_cast q.property.ne_zero
  refine ⟨(Prod.mk.inj j).1,?_⟩
  have k := (Prod.mk.inj j).2
  unfold Atlas.det at k
  split at k <;> split at k <;> simp_all

theorem level {A : Atlas} (h : DataMatch A) {N : ℕ} (hn : A.StrongAt N) : N = 37 := by
  apply Nat.eq_of_factorization_eq hn.pos.ne' (by decide)
  intro p
  by_cases pp : p.Prime
  · let q : Nat.Primes := ⟨p,pp⟩
    by_cases he : p = 37
    · have bad : ¬ A.good q := by rw [(h q).2]; exact not_not.mpr he
      have tr : A.trace q ≠ 0 := by rw [(h q).1,show q.val = 37 from he]; decide
      rw [show N.factorization p = 1 from (hn.bad q bad).mp tr,he]
      exact (Nat.Prime.factorization_self (by decide : Nat.Prime 37)).symm
    · have good := (hn.good q).mp ((h q).2.mpr he)
      rw [show N.factorization p = 0 from good]
      exact (Nat.factorization_eq_zero_of_not_dvd (fun d =>
        he ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 37)).mp d))).symm
  · rw [Nat.factorization_eq_zero_of_not_prime _ pp,Nat.factorization_eq_zero_of_not_prime _ pp]

theorem coeffMatch {A : Atlas} (h : DataMatch A) (n : ℕ) : A.coeff n = coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff]
    split
    · interval_cases n <;> simp [A.coeff_zero,A.coeff_one]
    rename_i hn
    let q : Nat.Primes := ⟨n.minFac, Nat.minFac_prime (by omega)⟩
    let m := n/q.val
    have hm : m < n := Nat.div_lt_self (by omega) q.property.two_le
    have hq : m/q.val < n := lt_of_le_of_lt (Nat.div_le_self _ _) hm
    have v := A.coeff_rec q m
    rw [show q.val*m = n from Nat.mul_div_cancel' (Nat.minFac_dvd n),ih _ hm,ih _ hq,(h q).1] at v
    rw [v]
    dsimp only
    unfold Atlas.det
    simp only [(h q).2, m, q]
    split_ifs <;> simp_all

#print axioms recover
#print axioms level
#print axioms coeffMatch
end
end FVLT.Curve37
