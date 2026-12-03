import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

namespace LiuSpan

open Module

/-- Finite greedy selection with an absolute deficit and a geometric decrease. -/
theorem greedy_selection {G : Type*} [DecidableEq G] (deficit : Finset G → ℝ)
    {D step cutoff : ℝ} (hD : 0 < D) (hstep : 0 < step)
    (hcutoff : 0 < cutoff) (hcutoffOne : cutoff ≤ 1)
    (hstart : deficit ∅ ≤ D)
    (hnext : ∀ t, cutoff * D < deficit t →
      ∃ g, deficit (insert g t) ≤ Real.exp (-step) * deficit t) :
    ∃ t : Finset G, deficit t ≤ cutoff * D ∧
      (t.card : ℝ) ≤ Real.log (1 / cutoff) / step + 1 := by
  have hselect (j : ℕ) : ∃ t : Finset G, t.card ≤ j ∧
      (deficit t ≤ cutoff * D ∨ deficit t ≤ Real.exp (-step * j) * D) := by
    induction j with
    | zero => exact ⟨∅, by simp, Or.inr (by simpa using hstart)⟩
    | succ j ih =>
      obtain ⟨t, ht, hsmall | hgeom⟩ := ih
      · exact ⟨t, ht.trans (Nat.le_succ _), Or.inl hsmall⟩
      · by_cases h : deficit t ≤ cutoff * D
        · exact ⟨t, ht.trans (Nat.le_succ _), Or.inl h⟩
        obtain ⟨g, hg⟩ := hnext t (lt_of_not_ge h)
        refine ⟨insert g t, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht), Or.inr ?_⟩
        calc
          deficit (insert g t) ≤ Real.exp (-step) * deficit t := hg
          _ ≤ Real.exp (-step) * (Real.exp (-step * j) * D) :=
            mul_le_mul_of_nonneg_left hgeom (Real.exp_nonneg _)
          _ = Real.exp (-step * (j + 1 : ℕ)) * D := by
            rw [← mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
            congr 2
            ring
  let L := Real.log (1 / cutoff) / step
  let j := ⌈L⌉₊
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg ((le_div_iff₀ hcutoff).2 (by linarith))) hstep.le
  have hj : L ≤ (j : ℝ) := Nat.le_ceil L
  have hcost : (j : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL).le
  have hlog : -step * (j : ℝ) ≤ Real.log cutoff := by
    have hmul := (div_le_iff₀ hstep).mp hj
    rw [one_div, Real.log_inv] at hmul
    linarith
  have hexp : Real.exp (-step * (j : ℝ)) ≤ cutoff := by
    rw [← Real.exp_log hcutoff]
    exact Real.exp_le_exp.mpr hlog
  obtain ⟨t, ht, hsmall | hgeom⟩ := hselect j
  · exact ⟨t, hsmall, (by exact_mod_cast ht : (t.card : ℝ) ≤ (j : ℝ)).trans hcost⟩
  · exact ⟨t, hgeom.trans (mul_le_mul_of_nonneg_right hexp hD.le),
      (by exact_mod_cast ht : (t.card : ℝ) ≤ (j : ℝ)).trans hcost⟩

variable {K X V : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup V] [Module K V] [Module.Finite K X] [Module.Finite K V]

abbrev translatedSpan {G : Type*} (M : G → X →ₗ[K] V)
    (S : Submodule K X) (t : Finset G) : Submodule K V :=
  t.sup (fun g => S.map (M g))

theorem rank_gain (F : Submodule K V) (f : X →ₗ[K] V) :
    finrank K (F ⊔ LinearMap.range f : Submodule K V) + finrank K (F.comap f) =
      finrank K F + finrank K X := by
  let U := F.comap f
  let fU := f.domRestrict U
  have hr : LinearMap.range fU = F ⊓ LinearMap.range f := by
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq, inf_comm]
  have hle : LinearMap.ker f ≤ U := by
    intro x hx
    change f x ∈ F
    rw [LinearMap.mem_ker.mp hx]
    exact F.zero_mem
  have hk : (LinearMap.ker fU).map U.subtype = LinearMap.ker f := by
    change ((LinearMap.ker f).comap U.subtype).map U.subtype = _
    rw [Submodule.map_comap_subtype]
    exact inf_eq_right.mpr hle
  have hkr : finrank K (LinearMap.ker fU) = finrank K (LinearMap.ker f) := by
    rw [← hk, Submodule.finrank_map_subtype_eq]
  have h₁ := LinearMap.finrank_range_add_finrank_ker fU
  rw [hr, hkr] at h₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker f
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq F (LinearMap.range f)
  change _ + finrank K U = _
  omega

/-- Once the compressed projection has the moment bound, the quotient gains dimension
at the exact rate used in Lemma 16.1. -/
theorem projected_rank_growth (M : X →ₗ[K] V) (F : Submodule K V)
    {η energy : ℝ} (hD : 0 < (finrank K V : ℝ)) (hη : 0 ≤ η)
    (hfirst : (finrank K (F.comap M) : ℝ) - η * (finrank K X : ℝ) ≤ energy)
    (hsecond : energy ^ 2 ≤
      ((finrank K F : ℝ) / (finrank K V : ℝ)) * (1 + η) * (finrank K X : ℝ) ^ 2)
    (hcutoff : 16 * η * (finrank K V : ℝ) <
      (finrank K V : ℝ) - (finrank K F : ℝ)) :
    (finrank K V : ℝ) - (finrank K (F ⊔ LinearMap.range M : Submodule K V) : ℝ) ≤
      (1 - 2 * (finrank K X : ℝ) / (5 * (finrank K V : ℝ))) *
        ((finrank K V : ℝ) - (finrank K F : ℝ)) := by
  let α := (finrank K F : ℝ) / (finrank K V : ℝ)
  let d := (finrank K X : ℝ)
  have ha : 0 ≤ α := by dsimp [α]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have htarget : 0 ≤ (α + (1 + η)) * d / 2 := by positivity
  have hAM : α * (1 + η) * d ^ 2 ≤ ((α + (1 + η)) * d / 2) ^ 2 := by
    have hs := sq_nonneg ((α - (1 + η)) * d)
    nlinarith only [hs]
  have he : energy ≤ (α + (1 + η)) * d / 2 := by
    have hs := hsecond.trans hAM
    by_contra! h
    have hs' := mul_self_lt_mul_self htarget h
    nlinarith only [hs, hs']
  have hr : (finrank K (F ⊔ LinearMap.range M : Submodule K V) : ℝ) +
      (finrank K (F.comap M) : ℝ) = (finrank K F : ℝ) + (finrank K X : ℝ) := by
    exact_mod_cast rank_gain F M
  have hdK : (finrank K (F.comap M) : ℝ) ≤ (α + 1 + 3 * η) * d / 2 := by
    change (finrank K (F.comap M) : ℝ) - η * d ≤ energy at hfirst
    linarith
  have haeq : α * (finrank K V : ℝ) = (finrank K F : ℝ) := by
    dsimp [α]
    field_simp
  have hc : 16 * η < 1 - α := by
    apply (lt_of_mul_lt_mul_right _ hD.le)
    nlinarith only [hcutoff, haeq]
  have hrate : (2 / 5 : ℝ) * (1 - α) ≤ (1 - α - 3 * η) / 2 := by
    linarith
  have hrateD := mul_le_mul_of_nonneg_right hrate hd
  have hins : (2 / 5 : ℝ) * (1 - α) * d ≤
      (finrank K (F ⊔ LinearMap.range M : Submodule K V) : ℝ) - (finrank K F : ℝ) := by
    change (finrank K (F ⊔ LinearMap.range M : Submodule K V) : ℝ) +
      (finrank K (F.comap M) : ℝ) = (finrank K F : ℝ) + d at hr
    linarith [hr, hrateD, hdK]
  have hrewrite : (2 / 5 : ℝ) * (1 - α) * d =
      2 * (finrank K X : ℝ) / (5 * (finrank K V : ℝ)) *
        ((finrank K V : ℝ) - (finrank K F : ℝ)) := by
    dsimp [α, d]
    field_simp
  rw [hrewrite] at hins
  linarith

/-- Lemma 16.1 from the two bounds for a selected compressed projection at each span. -/
theorem lemma16_1_from_projection_bounds {G : Type*}
    (M : G → X →ₗ[K] V) {η : ℝ}
    (hη : 0 < η) (hηtop : η < 1 / 16)
    (hD : 0 < (finrank K V : ℝ)) (hd : 0 < (finrank K X : ℝ))
    (hsize : (1 - η) * (finrank K X : ℝ) ≤ finrank K V)
    (hcomp : ∀ F : Submodule K V, ∃ (g : G) (energy : ℝ),
      (finrank K (F.comap (M g)) : ℝ) - η * (finrank K X : ℝ) ≤ energy ∧
      energy ^ 2 ≤ ((finrank K F : ℝ) / (finrank K V : ℝ)) *
        (1 + η) * (finrank K X : ℝ) ^ 2) :
    ∃ t : Finset G,
      (t.card : ℝ) * (finrank K X : ℝ) ≤
        (5 / 2 : ℝ) * (1 + Real.log (1 / (16 * η))) * (finrank K V : ℝ) ∧
      (1 - 16 * η) * (finrank K V : ℝ) ≤
        (finrank K (translatedSpan M ⊤ t) : ℝ) := by
  classical
  let D : ℝ := finrank K V
  let d : ℝ := finrank K X
  let a := 2 * d / (5 * D)
  have ha : 0 < a := by dsimp [a, d, D]; positivity
  let deficit (t : Finset G) := D - (finrank K (translatedSpan M ⊤ t) : ℝ)
  have hnext (t : Finset G) (hlarge : (16 * η) * D < deficit t) :
      ∃ g, deficit (insert g t) ≤ Real.exp (-a) * deficit t := by
    obtain ⟨g, energy, hfirst, hsecond⟩ := hcomp (translatedSpan M ⊤ t)
    have hgrow := projected_rank_growth (M g) (translatedSpan M ⊤ t) hD hη.le hfirst hsecond hlarge
    have heq : translatedSpan M ⊤ (insert g t) =
        translatedSpan M ⊤ t ⊔ LinearMap.range (M g) := by
      simp [translatedSpan, Finset.sup_insert, Submodule.map_top, sup_comm]
    have hgrow' : deficit (insert g t) ≤ (1 - a) * deficit t := by
      change D - (finrank K (translatedSpan M ⊤ (insert g t)) : ℝ) ≤ _
      rw [heq]
      exact hgrow
    have hcoef : 1 - a ≤ Real.exp (-a) := by
      linarith [Real.add_one_le_exp (-a)]
    have hnonneg : 0 ≤ deficit t := (mul_nonneg (by positivity) hD.le).trans hlarge.le
    exact ⟨g, hgrow'.trans (mul_le_mul_of_nonneg_right hcoef hnonneg)⟩
  obtain ⟨t, ht, hc⟩ := greedy_selection deficit hD ha
    (by positivity : 0 < 16 * η) (by linarith : 16 * η ≤ 1)
    (sub_le_self D (Nat.cast_nonneg _)) hnext
  have hcost := mul_le_mul_of_nonneg_right hc hd.le
  have hfactor : (Real.log (1 / (16 * η)) / a + 1) * d =
      (5 / 2 : ℝ) * D * Real.log (1 / (16 * η)) + d := by
    have hane : a ≠ 0 := ha.ne'
    have hna : a * ((5 / 2 : ℝ) * D) = d := by
      have hDne : D ≠ 0 := hD.ne'
      dsimp only [a]
      field_simp [hDne]
    rw [← hna]
    field_simp [hane]
  have hsize' : d ≤ (5 / 2 : ℝ) * D := by
    change (1 - η) * d ≤ D at hsize
    have h := mul_le_mul_of_nonneg_right (show (2 / 5 : ℝ) ≤ 1 - η by linarith) hd.le
    linarith
  change (t.card : ℝ) * d ≤ (Real.log (1 / (16 * η)) / a + 1) * d at hcost
  rw [hfactor] at hcost
  refine ⟨t, ?_, ?_⟩
  · change (t.card : ℝ) * d ≤ (5 / 2 : ℝ) * (1 + Real.log (1 / (16 * η))) * D
    linarith only [hcost, hsize']
  · change (1 - 16 * η) * D ≤ _
    dsimp [deficit] at ht
    linarith only [ht]

omit [Module.Finite K V] in
/-- Rank lost by restricting every translate to the same subspace. -/
theorem restricted_span_loss {G : Type*} (M : G → X →ₗ[K] V)
    (S : Submodule K X) (t : Finset G) :
    finrank K (translatedSpan M ⊤ t) ≤ finrank K (translatedSpan M S t) +
      t.card * (finrank K X - finrank K S) := by
  classical
  obtain ⟨U, hU⟩ := S.exists_isCompl
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S U
  rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hdim
  have hUdim : finrank K U = finrank K X - finrank K S := by omega
  have hspan : translatedSpan M ⊤ t =
      translatedSpan M S t ⊔ translatedSpan M U t := by
    change t.sup (fun g => (⊤ : Submodule K X).map (M g)) = _
    rw [← hU.sup_eq_top]
    simp only [Submodule.map_sup]
    exact Finset.sup_sup
  have hbound (u : Finset G) : finrank K (translatedSpan M U u) ≤ u.card * finrank K U := by
    induction u using Finset.induction_on with
    | empty => simp [translatedSpan]
    | @insert g u hg ih =>
      rw [translatedSpan, Finset.sup_insert, Finset.card_insert_of_notMem hg, Nat.add_mul, one_mul]
      change finrank K (U.map (M g) ⊔ translatedSpan M U u : Submodule K V) ≤ _
      have hs := Submodule.finrank_sup_add_finrank_inf_eq (U.map (M g)) (translatedSpan M U u)
      have hmap := Submodule.finrank_map_le (M g) U
      omega
  rw [hspan, ← hUdim]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (translatedSpan M S t) (translatedSpan M U t)
  have hle : finrank K (translatedSpan M S t ⊔ translatedSpan M U t : Submodule K V) ≤
      finrank K (translatedSpan M S t) + finrank K (translatedSpan M U t) := by omega
  exact hle.trans (Nat.add_le_add_left (hbound t) _)

omit [Module.Finite K X] [Module.Finite K V] in
/-- Rescaling by a common nonzero scalar preserves each marked image. -/
theorem map_smul_eq (S : Submodule K X) (M : X →ₗ[K] V)
    {a : K} (ha : a ≠ 0) : S.map (a • M) = S.map M := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨a • x, S.smul_mem a hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨a⁻¹ • x, S.smul_mem _ hx, by simp [smul_smul, ha]⟩

/-- The finite linear data shared by the span and the integral estimates.
The arithmetic construction must supply the marked maps and their prescribed normalization. -/
structure CommonSpanDatum (G : Type*) where
  ramifiedSource : Submodule K X
  fullTranslate : G → X →ₗ[K] V
  markedTranslate : G → X →ₗ[K] V
  normalization : K
  normalization_ne : normalization ≠ 0
  marked_eq : ∀ g, markedTranslate g = normalization • fullTranslate g

omit [Module.Finite K V] in
/-- Given the full-source span of Liu §16.2, restriction and normalization preserve the
claimed cardinality bound and cost at most another 2D/b² in dimension. -/
theorem span_of_full_source {G : Type*} (data : CommonSpanDatum (K := K) (X := X) (V := V) G)
    {b : ℝ} (hb : 9 ≤ b)
    (hcodim : (finrank K X : ℝ) - (finrank K data.ramifiedSource : ℝ) ≤
      b ^ (-8 : ℤ) * (finrank K X : ℝ))
    (hfull : ∃ t : Finset G,
      (t.card : ℝ) * (finrank K X : ℝ) ≤
        5 * (finrank K V : ℝ) * Real.log (1 + 2 * b ^ 2) ∧
      (1 - 2 / b ^ 2) * (finrank K V : ℝ) ≤
        (finrank K (translatedSpan data.fullTranslate ⊤ t) : ℝ)) :
    ∃ t : Finset G,
      (t.card : ℝ) * (finrank K data.ramifiedSource : ℝ) ≤
        5 * (finrank K V : ℝ) * Real.log (1 + 2 * b ^ 2) ∧
      (1 - 4 / b ^ 2) * (finrank K (⊤ : Submodule K V) : ℝ) ≤
        (finrank K (translatedSpan data.markedTranslate data.ramifiedSource t) : ℝ) := by
  classical
  obtain ⟨t, hcost, hdim⟩ := hfull
  have hsub := data.ramifiedSource.finrank_le
  have hsubR : (finrank K data.ramifiedSource : ℝ) ≤ finrank K X := by exact_mod_cast hsub
  refine ⟨t, (mul_le_mul_of_nonneg_left hsubR (by positivity)).trans hcost, ?_⟩
  rw [finrank_top]
  have hmarked : translatedSpan data.markedTranslate data.ramifiedSource t =
      translatedSpan data.fullTranslate data.ramifiedSource t := by
    simp only [translatedSpan, data.marked_eq, map_smul_eq _ _ data.normalization_ne]
  rw [hmarked]
  have hdimNat := restricted_span_loss data.fullTranslate data.ramifiedSource t
  have hloss : (finrank K (translatedSpan data.fullTranslate ⊤ t) : ℝ) ≤
      (finrank K (translatedSpan data.fullTranslate data.ramifiedSource t) : ℝ) +
        (t.card : ℝ) * ((finrank K X : ℝ) - (finrank K data.ramifiedSource : ℝ)) := by
    exact_mod_cast hdimNat
  have hbpos : 0 < b := by linarith
  have hlog : Real.log (1 + 2 * b ^ 2) ≤ 2 * b ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * b ^ 2 by positivity)
    linarith
  have hpow : 5 * b ^ (-8 : ℤ) * Real.log (1 + 2 * b ^ 2) ≤ 2 / b ^ 2 := by
    calc
      _ ≤ 5 * b ^ (-8 : ℤ) * (2 * b ^ 2) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := by
        rw [zpow_neg]
        have hb4 : 5 ≤ b ^ 4 := by
          calc
            (5 : ℝ) ≤ 9 ^ (4 : ℕ) := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) hb 4
        have hz : b ≠ 0 := hbpos.ne'
        field_simp [hz]
        nlinarith [mul_nonneg (show 0 ≤ b ^ 4 - 5 by linarith) (sq_nonneg (b ^ 2))]
  have hspent : (t.card : ℝ) * ((finrank K X : ℝ) - (finrank K data.ramifiedSource : ℝ)) ≤
      (2 / b ^ 2) * (finrank K V : ℝ) := by
    calc
      _ ≤ b ^ (-8 : ℤ) * ((t.card : ℝ) * (finrank K X : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hcodim (show 0 ≤ (t.card : ℝ) by positivity)]
      _ ≤ b ^ (-8 : ℤ) * (5 * (finrank K V : ℝ) * Real.log (1 + 2 * b ^ 2)) :=
        mul_le_mul_of_nonneg_left hcost (by positivity)
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ (finrank K V : ℝ) by positivity)]
  have h4 : (1 - 4 / b ^ 2) * (finrank K V : ℝ) =
      (1 - 2 / b ^ 2) * (finrank K V : ℝ) - (2 / b ^ 2) * (finrank K V : ℝ) := by ring
  rw [h4]
  linarith only [hdim, hloss, hspent]

/-- Proposition 16.2 from the compression estimates of Lemma 16.1 and the
Section 6 codimension bound, for the same marked translates. -/
theorem proposition16_2_from_projection_bounds {G : Type*}
    (data : CommonSpanDatum (K := K) (X := X) (V := V) G)
    {b : ℝ} (hb : 9 ≤ b)
    (hD : 0 < (finrank K V : ℝ)) (hd : 0 < (finrank K X : ℝ))
    (hcodim : (finrank K X : ℝ) - (finrank K data.ramifiedSource : ℝ) ≤
      b ^ (-8 : ℤ) * (finrank K X : ℝ))
    (hsize : (1 - 1 / (8 * b ^ 2)) * (finrank K X : ℝ) ≤ finrank K V)
    (hcomp : ∀ F : Submodule K V, ∃ (g : G) (energy : ℝ),
      (finrank K (F.comap (data.fullTranslate g)) : ℝ) -
        (1 / (8 * b ^ 2)) * (finrank K X : ℝ) ≤ energy ∧
      energy ^ 2 ≤ ((finrank K F : ℝ) / (finrank K V : ℝ)) *
        (1 + 1 / (8 * b ^ 2)) * (finrank K X : ℝ) ^ 2) :
    ∃ t : Finset G,
      (t.card : ℝ) * (finrank K data.ramifiedSource : ℝ) ≤
        5 * (finrank K V : ℝ) * Real.log (1 + 2 * b ^ 2) ∧
      (1 - 4 / b ^ 2) * (finrank K V : ℝ) ≤
        (finrank K (translatedSpan data.markedTranslate data.ramifiedSource t) : ℝ) := by
  have hbpos : 0 < b := by linarith
  have hb2 : (81 : ℝ) ≤ b ^ 2 := by nlinarith
  let η := (1 : ℝ) / (8 * b ^ 2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηtop : η < 1 / 16 := by
    dsimp [η]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  obtain ⟨t, hcost, hspan⟩ :=
    lemma16_1_from_projection_bounds data.fullTranslate hη hηtop hD hd hsize hcomp
  have hδ : 16 * η = 2 / b ^ 2 := by dsimp [η]; ring
  rw [hδ] at hcost hspan
  have hinv : (1 : ℝ) / (2 / b ^ 2) = b ^ 2 / 2 := by field_simp
  rw [hinv] at hcost
  have hlog := Real.log_le_log (show 0 < b ^ 2 / 2 by positivity)
    (show b ^ 2 / 2 ≤ 1 + 2 * b ^ 2 by nlinarith [sq_nonneg b])
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hx := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hx
    norm_num at hx
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlogOne : 1 ≤ Real.log (1 + 2 * b ^ 2) := by
    have h := Real.log_le_log (show (0 : ℝ) < 4 by norm_num)
      (show (4 : ℝ) ≤ 1 + 2 * b ^ 2 by linarith)
    linarith
  have hcost' : (t.card : ℝ) * (finrank K X : ℝ) ≤
      5 * (finrank K V : ℝ) * Real.log (1 + 2 * b ^ 2) := by
    have h := mul_le_mul_of_nonneg_right
      (show (5 / 2 : ℝ) * (1 + Real.log (b ^ 2 / 2)) ≤ 5 * Real.log (1 + 2 * b ^ 2) by linarith)
      hD.le
    linarith only [hcost, h]
  simpa only [finrank_top] using span_of_full_source data hb hcodim ⟨t, hcost', hspan⟩

end LiuSpan

namespace LiuSpan

open Module
open scoped BigOperators

section HilbertData

variable {G X T : Type*} [Group G]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

/-- The squared Hilbert–Schmidt norm in an orthonormal basis of the domain. -/
noncomputable def hsSquared {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (M : E →ₗ[ℂ] F) : ℝ :=
  ∑ i, ‖M (stdOrthonormalBasis ℂ E i)‖ ^ 2

/-- Finite Hilbert data of §16.1 in Liu's Euclidean coordinates. This interface
retains the invariant good space, the single Poincaré map, and the actual
marked maps needed by the norm and clearing estimates. -/
structure MarkedPeterssonDatum (G X T : Type*) [Group G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] where
  ramifiedSource : Submodule ℂ X
  goodSpace : Submodule ℂ T
  act : G → T ≃ₗᵢ[ℂ] T
  act_one : ∀ v, act 1 v = v
  act_mul : ∀ g h v, act (g * h) v = act g (act h v)
  good_invariant : ∀ g v, v ∈ goodSpace → act g v ∈ goodSpace
  petersson : X →ₗ[ℂ] T
  normalization : ℂ
  normalization_ne : normalization ≠ 0
  marked : G → X →ₗ[ℂ] goodSpace

variable (A : MarkedPeterssonDatum G X T)

noncomputable def fullMap (g : G) : X →ₗ[ℂ] A.goodSpace :=
  A.goodSpace.orthogonalProjectionOnto.toLinearMap.comp
    ((A.act g).toLinearIsometry.toLinearMap.comp A.petersson)

/-- Compatibility of the §22.3 maps with the §16.1 projection and the common scalar. -/
def MarkedNormalization : Prop :=
  ∀ g, A.marked g = A.normalization • fullMap A g

/-- Proposition 9.2 on the actual normalized Petersson map. -/
def FirstMoment (b : ℝ) : Prop :=
  ∀ U : Submodule ℂ X,
    (finrank ℂ U : ℝ) - 5 * b ^ (-4 : ℤ) * (finrank ℂ X : ℝ) ≤
      hsSquared ((A.goodSpace.orthogonalProjectionOnto.toLinearMap.comp A.petersson).comp
        U.starProjection.toLinearMap)

/-- Proposition 9.3 on that same map, with D determined by the good space. -/
def MixedMoment [Fintype G] (b : ℝ) : Prop :=
  (finrank ℂ A.goodSpace : ℝ) *
      ((∑ g : G, hsSquared (A.petersson.adjoint.comp
        ((A.act g).toLinearIsometry.toLinearMap.comp A.petersson))) / Fintype.card G) ≤
    (1 + 9 * b ^ (-4 : ℤ)) * (finrank ℂ X : ℝ) ^ 2

noncomputable def compressedEnergy (F : Submodule ℂ A.goodSpace) (g : G) : ℝ :=
  hsSquared (E := X) (F := A.goodSpace) (F.starProjection.toLinearMap.comp (fullMap A g))

/-- Exact intermediate statement between the two Petersson moments and the
proved greedy lemma. The energy is the actual projected operator norm. -/
def SelectedProjectionBounds (η : ℝ) : Prop :=
  ∀ F : Submodule ℂ A.goodSpace, ∃ g : G,
    (finrank ℂ (F.comap (fullMap A g)) : ℝ) - η * (finrank ℂ X : ℝ) ≤
      compressedEnergy A F g ∧
    (compressedEnergy A F g) ^ 2 ≤
      ((finrank ℂ F : ℝ) / (finrank ℂ A.goodSpace : ℝ)) *
        (1 + η) * (finrank ℂ X : ℝ) ^ 2

/-- Finite averaging produces a single translate meeting both constraints. The
compressed upper bound before selection is the trace calculation in Lemma 16.1. -/
theorem selected_of_average [Fintype G] {η : ℝ}
    (hlower : ∀ (F : Submodule ℂ A.goodSpace) (g : G),
      (finrank ℂ (F.comap (fullMap A g)) : ℝ) - η * (finrank ℂ X : ℝ) ≤
        compressedEnergy A F g)
    (havg : ∀ F : Submodule ℂ A.goodSpace,
      ((∑ g : G, compressedEnergy A F g) / (Fintype.card G : ℝ)) ^ 2 ≤
        ((finrank ℂ F : ℝ) / (finrank ℂ A.goodSpace : ℝ)) *
          (1 + η) * (finrank ℂ X : ℝ) ^ 2) :
    SelectedProjectionBounds A η := by
  classical
  intro F
  let average := (∑ g : G, compressedEnergy A F g) / (Fintype.card G : ℝ)
  have hcard : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ g : G, compressedEnergy A F g) ≤ ∑ _ : G, average := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, average]
    exact le_of_eq (by field_simp [hcard.ne'])
  obtain ⟨g, _, hg⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨g, hlower F g, ?_⟩
  have hn : 0 ≤ compressedEnergy A F g := by
    dsimp [compressedEnergy, hsSquared]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact (pow_le_pow_left₀ hn hg 2).trans (havg F)

/-- The conditional span result uses the exact normalized map and the original
ramified source. The hypotheses name the remaining inputs from §§6 and 9. -/
theorem proposition16_2_on_marked_datum {b : ℝ} (hb : 9 ≤ b)
    (hD : 0 < (finrank ℂ A.goodSpace : ℝ)) (hd : 0 < (finrank ℂ X : ℝ))
    (hnormal : MarkedNormalization A)
    (hcodim : (finrank ℂ X : ℝ) - (finrank ℂ A.ramifiedSource : ℝ) ≤
      b ^ (-8 : ℤ) * (finrank ℂ X : ℝ))
    (hcomp : SelectedProjectionBounds A (1 / (8 * b ^ 2))) :
    ∃ t : Finset G,
      (t.card : ℝ) * (finrank ℂ A.ramifiedSource : ℝ) ≤
        5 * (finrank ℂ A.goodSpace : ℝ) * Real.log (1 + 2 * b ^ 2) ∧
      (1 - 4 / b ^ 2) * (finrank ℂ A.goodSpace : ℝ) ≤
        (finrank ℂ (translatedSpan A.marked A.ramifiedSource t) : ℝ) := by
  let data : CommonSpanDatum (K := ℂ) (X := X) (V := A.goodSpace) G :=
    ⟨A.ramifiedSource, fullMap A, A.marked, A.normalization, A.normalization_ne, hnormal⟩
  obtain ⟨g, hlow, hup⟩ := hcomp ⊥
  rw [finrank_bot] at hup
  norm_num at hup
  have hzero : compressedEnergy A (⊥ : Submodule ℂ A.goodSpace) g = 0 := by
    nlinarith [sq_nonneg (compressedEnergy A (⊥ : Submodule ℂ A.goodSpace) g)]
  have hbound := (LinearMap.range (fullMap A g)).finrank_le
  have hboundR : (finrank ℂ (LinearMap.range (fullMap A g)) : ℝ) ≤
      finrank ℂ A.goodSpace := by exact_mod_cast hbound
  have hmass := rank_gain (⊥ : Submodule ℂ A.goodSpace) (fullMap A g)
  rw [bot_sup_eq, finrank_bot, zero_add] at hmass
  have hmassR : (finrank ℂ (LinearMap.range (fullMap A g)) : ℝ) +
      (finrank ℂ ((⊥ : Submodule ℂ A.goodSpace).comap (fullMap A g)) : ℝ) =
        finrank ℂ X := by exact_mod_cast hmass
  have hsize : (1 - 1 / (8 * b ^ 2)) * (finrank ℂ X : ℝ) ≤
      finrank ℂ A.goodSpace := by
    rw [hzero] at hlow
    linarith only [hlow, hboundR, hmassR]
  exact proposition16_2_from_projection_bounds data hb hD hd hcodim hsize
    (fun F => by
      obtain ⟨g, h₁, h₂⟩ := hcomp F
      exact ⟨g, compressedEnergy A F g, h₁, h₂⟩)

end HilbertData
end LiuSpan

#print axioms LiuSpan.greedy_selection
#print axioms LiuSpan.rank_gain
#print axioms LiuSpan.projected_rank_growth
#print axioms LiuSpan.lemma16_1_from_projection_bounds
#print axioms LiuSpan.restricted_span_loss
#print axioms LiuSpan.map_smul_eq
#print axioms LiuSpan.span_of_full_source
#print axioms LiuSpan.proposition16_2_from_projection_bounds
#print axioms LiuSpan.proposition16_2_on_marked_datum
#print axioms LiuSpan.selected_of_average
