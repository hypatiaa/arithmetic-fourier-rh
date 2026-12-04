import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# FVLT II.3c Superclass & Exact-Conductor Harmonic Bridge

Formalizes Sol's Deliverable 2 from `FVLT_MOBIUS_BETTI_AUDIT_20261204/REPORT.md`
(matching Kernel Statement `THM-II.3c-SUPERCLASS-HASSE-HARMONIC-BRIDGE`):
1. Defines the ambient signal space `ZMod N → ℂ`, the exact-conductor Fourier basis
   `chiMode hqN b` (`b : (ZMod q)ˣ`, `q ∣ N`), the exact-conductor subspace `H_q hqN`,
   the Ramanujan sum `ramanujanSum hqN`, and the unit-averaging projector `superclassProj N`.
2. Proves `superclassProj` is linear, unit-invariant, and idempotent (`P² = P`).
3. Using `ZMod.unitsMap_surjective`, proves `superclassProj N (chiMode hqN b) = (φ(q))⁻¹ • c_q`
   for every primitive unit `b : (ZMod q)ˣ`, and hence the exact image theorem:
   `Submodule.map (superclassProjLM N) (H_q hqN) = Submodule.span ℂ {ramanujanSum hqN}`.
4. Proves orthogonality `⟨chiMode hq₁ b₁, chiMode hq₂ b₂⟩_N = N` iff `q₁ = q₂` and `b₁.val = b₂.val`,
   giving `finrank ℂ (H_q hqN) = φ(q)`, `⟨c_q, c_q⟩_N = N * φ(q)`, `⟨c_{q₁}, c_{q₂}⟩_N = 0` for
   `q₁ ≠ q₂`, and the exact phase-loss identity:
   `∑ q ∈ N.divisors, (q.totient - 1) = N - N.divisors.card`.
-/

namespace FVLT.SuperclassConductor

open scoped BigOperators

/-- Additive character on `ZMod m` (`m ≠ 0`): `e(a.val / m)`. -/
noncomputable def addCharMod (m : ℕ) [NeZero m] (a : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) / (m : ℂ)))

lemma addCharMod_zero (m : ℕ) [NeZero m] : addCharMod m 0 = 1 := by
  simp [addCharMod]

lemma addCharMod_add (m : ℕ) [NeZero m] (a b : ZMod m) :
    addCharMod m (a + b) = addCharMod m a * addCharMod m b := by
  unfold addCharMod
  rw [← Complex.exp_add]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmod : (a + b).val % m = (a.val + b.val) % m := by
    rw [ZMod.val_add]
    exact Nat.mod_mod _ m
  have hdiv : (m : ℤ) ∣ (((a + b).val : ℤ) - ((a.val : ℤ) + (b.val : ℤ))) := by
    rw [← Int.modEq_iff_dvd]
    exact_mod_cast hmod.symm
  rcases hdiv with ⟨k, hk⟩
  have hk' : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) + (m : ℂ) * (k : ℂ) := by
    have := congrArg (Int.cast : ℤ → ℂ) hk
    push_cast at this
    linear_combination this
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  rw [hk']
  field_simp [hm0]

lemma addCharMod_neg (m : ℕ) [NeZero m] (a : ZMod m) :
    addCharMod m (-a) = (addCharMod m a)⁻¹ := by
  have h := addCharMod_add m (-a) a
  rw [neg_add_cancel, addCharMod_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

lemma addCharMod_star (m : ℕ) [NeZero m] (a : ZMod m) :
    star (addCharMod m a) = addCharMod m (-a) := by
  rw [addCharMod_neg]
  unfold addCharMod
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  have hfmt : 2 * Real.pi * Complex.I * ((a.val : ℂ) / (m : ℂ)) =
      (((2 * Real.pi * ((a.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hfmt, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma addCharMod_nat_mul (m : ℕ) [NeZero m] (k : ℕ) (a : ZMod m) :
    addCharMod m ((k : ZMod m) * a) = (addCharMod m a) ^ k := by
  induction k with
  | zero => simp [addCharMod_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, addCharMod_add, ih, pow_succ]

lemma addCharMod_eq_one_iff (m : ℕ) [NeZero m] (a : ZMod m) :
    addCharMod m a = 1 ↔ a = 0 := by
  constructor
  · intro h
    unfold addCharMod at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hfmt : 2 * Real.pi * Complex.I * ((a.val : ℂ) / (m : ℂ)) =
        (((2 * Real.pi * ((a.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hfmt2 : (k : ℤ) * (2 * Real.pi * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hfmt, hfmt2] at hk
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one] at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hre : (a.val : ℝ) / (m : ℝ) = k := by
      have him' : (a.val : ℝ) / (m : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
        linarith
      exact mul_right_cancel₀ hpi him'
    have hlt : (a.val : ℝ) / (m : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast (NeZero.pos m))]
      exact_mod_cast ZMod.val_lt a
    have hnonneg : (0 : ℝ) ≤ (a.val : ℝ) / (m : ℝ) := by positivity
    have hk0 : k = 0 := by
      have hk_lt : (k : ℝ) < 1 := hre ▸ hlt
      have hk_ge : (0 : ℝ) ≤ (k : ℝ) := hre ▸ hnonneg
      have hk1 : k < 1 := by exact_mod_cast hk_lt
      have hk2 : 0 ≤ k := by exact_mod_cast hk_ge
      omega
    subst hk0
    simp only [Int.cast_zero, div_eq_zero_iff] at hre
    rcases hre with hav | hm_zero
    · have ha0 : a.val = 0 := by exact_mod_cast hav
      exact (ZMod.val_eq_zero a).mp ha0
    · exact absurd hm_zero hm0
  · intro ha
    subst ha
    exact addCharMod_zero m

lemma sum_addCharMod_eq_ite (m : ℕ) [NeZero m] (c : ZMod m) :
    (∑ x : ZMod m, addCharMod m (c * x)) = if c = 0 then (m : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [addCharMod_zero, ZMod.card]
  · have hne : addCharMod m c ≠ 1 := by
      intro h
      exact hc ((addCharMod_eq_one_iff m c).mp h)
    have hpow : (addCharMod m c) ^ m = 1 := by
      rw [← addCharMod_nat_mul]
      simp [addCharMod_zero]
    simp only [hc, ite_false]
    have hsum : (∑ x : ZMod m, addCharMod m (c * x)) =
        ∑ k ∈ Finset.range m, (addCharMod m c) ^ k := by
      rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne m) with ⟨n, rfl⟩
      let e : Fin (n + 1) ≃ ZMod (n + 1) :=
        { toFun := fun i => (i.1 : ZMod (n + 1))
          invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
          left_inv := fun i => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
          right_inv := fun x => ZMod.natCast_zmod_val x }
      rw [← Fintype.sum_equiv e (fun i => addCharMod (n + 1) (c * (i.1 : ZMod (n + 1))))
        (fun x => addCharMod (n + 1) (c * x)) (fun _ => rfl)]
      rw [Fin.sum_univ_eq_sum_range (fun k => addCharMod (n + 1) (c * (k : ZMod (n + 1))))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, addCharMod_nat_mul]
    rw [hsum, geom_sum_eq hne, hpow, sub_self, zero_div]

/-- Exact-conductor mode on `ZMod N` associated with `q ∣ N` and primitive residue `b : (ZMod q)ˣ`. -/
noncomputable def chiMode {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N) (b : (ZMod q)ˣ)
    (x : ZMod N) : ℂ :=
  addCharMod q ((b : ZMod q) * ZMod.castHom hqN (ZMod q) x)

/-- Ramanujan sum `c_q(x) = ∑_{b ∈ (ZMod q)ˣ} e(b x / q)` lifted to `ZMod N`. -/
noncomputable def ramanujanSum {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N)
    (x : ZMod N) : ℂ :=
  ∑ b : (ZMod q)ˣ, chiMode hqN b x

/-- Exact-conductor subspace `H_q ⊆ (ZMod N → ℂ)` spanned by primitive conductor-`q` modes. -/
noncomputable def H_q {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N) :
    Submodule ℂ (ZMod N → ℂ) :=
  Submodule.span ℂ (Set.range (chiMode hqN))

/-- Unit-scaling superclass averaging projector `P_N f(x) = φ(N)⁻¹ ∑_{u ∈ (ZMod N)ˣ} f(u x)`. -/
noncomputable def superclassProj (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ((Nat.totient N : ℂ)⁻¹) * ∑ u : (ZMod N)ˣ, f ((u : ZMod N) * x)

/-- `superclassProj N` as a `ℂ`-linear endomorphism of `ZMod N → ℂ`. -/
noncomputable def superclassProjLM (N : ℕ) [NeZero N] : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun := superclassProj N
  map_add' f g := by
    ext x
    simp [superclassProj, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    ext x
    simp only [superclassProj, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

/-- Ambient `L²(ZMod N)` inner product `∑ x, conj (f x) * g x`. -/
noncomputable def innerN (N : ℕ) [NeZero N] (f g : ZMod N → ℂ) : ℂ :=
  ∑ x : ZMod N, star (f x) * g x

lemma totient_ne_zero_complex (N : ℕ) [NeZero N] : (Nat.totient N : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'

/-- `superclassProj N` produces unit-invariant functions. -/
theorem superclassProj_unit_invariant (N : ℕ) [NeZero N] (f : ZMod N → ℂ)
    (v : (ZMod N)ˣ) (x : ZMod N) :
    superclassProj N f ((v : ZMod N) * x) = superclassProj N f x := by
  unfold superclassProj
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u => ?_
  simp [mul_assoc]

/-- `superclassProj N` is idempotent: `P_N (P_N f) = P_N f`. -/
theorem superclassProj_idempotent (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    superclassProj N (superclassProj N f) = superclassProj N f := by
  ext x
  unfold superclassProj
  have hinv : ∀ u : (ZMod N)ˣ,
      ((Nat.totient N : ℂ)⁻¹) * ∑ v : (ZMod N)ˣ, f ((v : ZMod N) * ((u : ZMod N) * x)) =
        ((Nat.totient N : ℂ)⁻¹) * ∑ v : (ZMod N)ˣ, f ((v : ZMod N) * x) := by
    intro u
    exact superclassProj_unit_invariant N f u x
  simp_rw [hinv, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  have hφ := totient_ne_zero_complex N
  field_simp [hφ]

/-- Uniform-fiber summation lemma over finite types. -/
lemma sum_comp_const_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (φ : α → β) (k : ℕ) (hfib : ∀ y : β, Fintype.card {x : α // φ x = y} = k)
    (g : β → ℂ) :
    ∑ x : α, g (φ x) = (k : ℂ) * ∑ y : β, g y := by
  have hsplit : ∑ x : α, g (φ x) =
      ∑ y : β, ∑ x ∈ Finset.univ.filter (fun z : α => φ z = y), g (φ x) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset α) φ (fun x => g (φ x))]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcongr : ∑ x ∈ Finset.univ.filter (fun z : α => φ z = y), g (φ x) =
      ∑ _x ∈ Finset.univ.filter (fun z : α => φ z = y), g y := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun z : α => φ z = y)).card = k := by
    rw [← Fintype.card_coe]
    have heq : Fintype.card ↥(Finset.univ.filter (fun z : α => φ z = y)) =
        Fintype.card {x : α // φ x = y} :=
      Fintype.card_congr
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    rw [heq, hfib y]
  rw [hcard]

/-- Surjective group homomorphisms have uniform fiber sizes, scaling sums by `|G| / |H|`. -/
lemma sum_comp_surjective_monoidHom {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (φ : G →* H) (hsurj : Function.Surjective φ) (g : H → ℂ) :
    (Fintype.card H : ℂ) * (∑ x : G, g (φ x)) =
      (Fintype.card G : ℂ) * (∑ y : H, g y) := by
  have hfib : ∀ y : H, Fintype.card {x : G // φ x = y} = Fintype.card {x : G // φ x = 1} := by
    intro y
    obtain ⟨x₀, hx₀⟩ := hsurj y
    refine Fintype.card_congr
      { toFun := fun x => ⟨x₀⁻¹ * x.1, by simp [hx₀, x.2]⟩
        invFun := fun k => ⟨x₀ * k.1, by simp [hx₀, k.2]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun k => Subtype.ext (by simp) }
  have hgen := sum_comp_const_fiber φ (Fintype.card {x : G // φ x = 1}) hfib g
  have hcard := sum_comp_const_fiber φ (Fintype.card {x : G // φ x = 1}) hfib (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcard
  calc
    (Fintype.card H : ℂ) * ∑ x : G, g (φ x)
        = (Fintype.card H : ℂ) * ((Fintype.card {x : G // φ x = 1} : ℂ) * ∑ y : H, g y) := by
          rw [hgen]
    _ = ((Fintype.card {x : G // φ x = 1} : ℂ) * (Fintype.card H : ℂ)) * ∑ y : H, g y := by ring
    _ = (Fintype.card G : ℂ) * ∑ y : H, g y := by rw [← hcard]

/-- Projecting any primitive conductor-`q` mode yields `(φ(q))⁻¹ • c_q`. -/
theorem superclassProj_chiMode {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N)
    (b : (ZMod q)ˣ) :
    superclassProj N (chiMode hqN b) = ((Nat.totient q : ℂ)⁻¹) • ramanujanSum hqN := by
  ext x
  unfold superclassProj chiMode ramanujanSum
  simp only [Pi.smul_apply, smul_eq_mul]
  let g : (ZMod q)ˣ → ℂ := fun v =>
    addCharMod q (((b * v : (ZMod q)ˣ) : ZMod q) * ZMod.castHom hqN (ZMod q) x)
  have hcast : ∀ u : (ZMod N)ˣ,
      addCharMod q ((b : ZMod q) * ZMod.castHom hqN (ZMod q) ((u : ZMod N) * x)) =
        g (ZMod.unitsMap hqN u) := by
    intro u
    dsimp [g]
    have hmul : ZMod.castHom hqN (ZMod q) ((u : ZMod N) * x) =
        ((ZMod.unitsMap hqN u : (ZMod q)ˣ) : ZMod q) * ZMod.castHom hqN (ZMod q) x := by
      rw [map_mul]
      rfl
    change addCharMod q ((b : ZMod q) * ZMod.castHom hqN (ZMod q) ((u : ZMod N) * x)) = _
    rw [hmul, ← mul_assoc, ZMod.castHom_apply]
  simp_rw [hcast]
  have havg := sum_comp_surjective_monoidHom (ZMod.unitsMap hqN) (ZMod.unitsMap_surjective hqN) g
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at havg
  have hreindex : (∑ v : (ZMod q)ˣ, g v) =
      ∑ v : (ZMod q)ˣ, addCharMod q ((v : ZMod q) * ZMod.castHom hqN (ZMod q) x) := by
    refine Fintype.sum_equiv (Equiv.mulLeft b) g
      (fun v => addCharMod q ((v : ZMod q) * ZMod.castHom hqN (ZMod q) x)) fun v => by
      dsimp [g]
  have hφN := totient_ne_zero_complex N
  have hφq := totient_ne_zero_complex q
  rw [hreindex] at havg
  calc
    (Nat.totient N : ℂ)⁻¹ * ∑ u : (ZMod N)ˣ, g (ZMod.unitsMap hqN u)
        = ((Nat.totient N : ℂ)⁻¹ * (Nat.totient q : ℂ)⁻¹) *
            ((Nat.totient q : ℂ) * ∑ u : (ZMod N)ˣ, g (ZMod.unitsMap hqN u)) := by
          field_simp [hφN, hφq]
    _ = ((Nat.totient N : ℂ)⁻¹ * (Nat.totient q : ℂ)⁻¹) *
            ((Nat.totient N : ℂ) *
              ∑ v : (ZMod q)ˣ, addCharMod q ((v : ZMod q) * ZMod.castHom hqN (ZMod q) x)) := by
          rw [havg]
    _ = (Nat.totient q : ℂ)⁻¹ *
          ∑ v : (ZMod q)ˣ, addCharMod q ((v : ZMod q) * ZMod.castHom hqN (ZMod q) x) := by
          field_simp [hφN, hφq]

lemma ramanujanSum_mem_Hq {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N) :
    ramanujanSum hqN ∈ H_q hqN := by
  have hr : ramanujanSum hqN = ∑ b : (ZMod q)ˣ, chiMode hqN b := by
    ext x; simp [ramanujanSum]
  rw [hr, H_q]
  exact Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨b, rfl⟩

/-- `ramanujanSum hqN` is fixed by `superclassProj N`. -/
theorem superclassProj_ramanujanSum {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N) :
    superclassProj N (ramanujanSum hqN) = ramanujanSum hqN := by
  have hr : ramanujanSum hqN = ∑ b : (ZMod q)ˣ, chiMode hqN b := by
    ext x; simp [ramanujanSum]
  have hlin : superclassProj N (ramanujanSum hqN) =
      ∑ b : (ZMod q)ˣ, superclassProj N (chiMode hqN b) := by
    rw [hr]
    exact map_sum (superclassProjLM N) _ _
  rw [hlin]
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, superclassProj_chiMode hqN,
    Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  have hφq := totient_ne_zero_complex q
  field_simp [hφq]

/-- **Main II.3c Projection Theorem**: `P_N(H_q) = ℂ · c_q`. -/
theorem superclassProj_image_Hq {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N) :
    Submodule.map (superclassProjLM N) (H_q hqN) = Submodule.span ℂ {ramanujanSum hqN} := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, H_q, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    change superclassProj N (chiMode hqN b) ∈ Submodule.span ℂ {ramanujanSum hqN}
    rw [superclassProj_chiMode hqN]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨ramanujanSum hqN, ramanujanSum_mem_Hq hqN, superclassProj_ramanujanSum hqN⟩

/-- Lift of `chiMode hqN b` to an exact frequency on `ZMod N`: `freq = (N / q) * b.val`. -/
lemma chiMode_eq_addCharMod_N {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N)
    (b : (ZMod q)ˣ) (x : ZMod N) :
    chiMode hqN b x =
      addCharMod N (((((N / q : ℕ) * (b : ZMod q).val : ℕ) : ZMod N)) * x) := by
  unfold chiMode addCharMod
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hNq : (N / q) * q = N := Nat.div_mul_cancel hqN
  have hdvd₁ : (N : ℤ) ∣
      ((((((N / q : ℕ) * (b : ZMod q).val : ℕ) : ZMod N) * x).val : ℤ) -
        ((N / q : ℕ) * (b : ZMod q).val * x.val : ℤ)) := by
    rw [← Int.modEq_iff_dvd]
    exact_mod_cast (by
      rw [Nat.ModEq, ZMod.val_mul, ZMod.val_natCast]
      simp only [Nat.mul_mod, Nat.mod_mod, Nat.mod_eq_of_lt (ZMod.val_lt x)])
  have hdvd₂ : (q : ℤ) ∣
      ((((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℤ) -
        ((b : ZMod q).val * x.val : ℤ)) := by
    rw [← Int.modEq_iff_dvd]
    exact_mod_cast (by
      rw [Nat.ModEq, ZMod.val_mul, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
      simp only [Nat.mul_mod, Nat.mod_mod, Nat.mod_eq_of_lt (ZMod.val_lt (b : ZMod q))])
  have hdvd₂' : (N : ℤ) ∣
      ((N / q : ℕ) : ℤ) * (((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℤ) -
        ((N / q : ℕ) * (b : ZMod q).val * x.val : ℤ) := by
    have hscaled : ((N / q : ℕ) : ℤ) * (q : ℤ) ∣
        ((N / q : ℕ) : ℤ) * ((((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℤ) -
          ((b : ZMod q).val * x.val : ℤ)) :=
      mul_dvd_mul_left _ hdvd₂
    have hNqZ : ((N / q : ℕ) : ℤ) * (q : ℤ) = (N : ℤ) := by exact_mod_cast hNq
    rw [hNqZ] at hscaled
    convert hscaled using 1
    ring
  have hdvd : (N : ℤ) ∣
      ((((((N / q : ℕ) * (b : ZMod q).val : ℕ) : ZMod N) * x).val : ℤ) -
        ((N / q : ℕ) : ℤ) * (((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℤ)) := by
    convert dvd_sub hdvd₁ hdvd₂' using 1
    ring
  rcases hdvd with ⟨k, hk⟩
  have hk' : ((((((N / q : ℕ) * (b : ZMod q).val : ℕ) : ZMod N) * x).val : ℂ)) =
      ((N / q : ℕ) : ℂ) * (((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℂ) +
        (N : ℂ) * (k : ℂ) := by
    have := congrArg (Int.cast : ℤ → ℂ) hk
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at this
    calc
      (((((N / q * (b : ZMod q).val : ℕ) : ZMod N) * x).val : ℂ))
          = (((((N / q * (b : ZMod q).val : ℕ) : ZMod N) * x).val : ℂ) -
              ((N / q : ℕ) : ℂ) * (((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℂ)) +
            ((N / q : ℕ) : ℂ) * (((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℂ) := by ring
      _ = (N : ℂ) * (k : ℂ) +
            ((N / q : ℕ) : ℂ) * (((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℂ) := by
            rw [this]
      _ = _ := by ring
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  have hNqC : ((N / q : ℕ) : ℂ) * (q : ℂ) = (N : ℂ) := by exact_mod_cast hNq
  rw [hk']
  have hdiv :
      (((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℂ) / (q : ℂ) =
      (((N / q : ℕ) : ℂ) * (((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℂ) +
        (N : ℂ) * (k : ℂ)) / (N : ℂ) - (k : ℂ) := by
    field_simp [hN0, hq0]
    linear_combination -(((b : ZMod q) * ZMod.castHom hqN (ZMod q) x).val : ℂ) * hNqC
  rw [hdiv, Int.cast_neg]
  ring

/-- Distinct `(q, b)` pairs yield distinct frequencies in `ZMod N`. -/
lemma conductor_freq_inj {N q₁ q₂ : ℕ} [NeZero N] [NeZero q₁] [NeZero q₂]
    (hq₁ : q₁ ∣ N) (hq₂ : q₂ ∣ N) (b₁ : (ZMod q₁)ˣ) (b₂ : (ZMod q₂)ˣ)
    (heq : (((N / q₁ : ℕ) * (b₁ : ZMod q₁).val : ℕ) : ZMod N) =
      (((N / q₂ : ℕ) * (b₂ : ZMod q₂).val : ℕ) : ZMod N)) :
    q₁ = q₂ ∧ (b₁ : ZMod q₁).val = (b₂ : ZMod q₂).val := by
  have hlt₁ : (N / q₁) * (b₁ : ZMod q₁).val < N := by
    have hq₁pos : 0 < N / q₁ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hq₁) (NeZero.pos q₁)
    calc
      (N / q₁) * (b₁ : ZMod q₁).val < (N / q₁) * q₁ :=
        Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hq₁pos
      _ = N := Nat.div_mul_cancel hq₁
  have hlt₂ : (N / q₂) * (b₂ : ZMod q₂).val < N := by
    have hq₂pos : 0 < N / q₂ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hq₂) (NeZero.pos q₂)
    calc
      (N / q₂) * (b₂ : ZMod q₂).val < (N / q₂) * q₂ :=
        Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hq₂pos
      _ = N := Nat.div_mul_cancel hq₂
  have hnat : (N / q₁) * (b₁ : ZMod q₁).val = (N / q₂) * (b₂ : ZMod q₂).val := by
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hval
  have hgcd₁ : Nat.gcd N ((N / q₁) * (b₁ : ZMod q₁).val) = N / q₁ := by
    have hNq₁ : N = (N / q₁) * q₁ := (Nat.div_mul_cancel hq₁).symm
    conv_lhs => arg 1; rw [hNq₁]
    rw [Nat.gcd_mul_left]
    have hcop : Nat.Coprime q₁ (b₁ : ZMod q₁).val := (ZMod.val_coe_unit_coprime b₁).symm
    rw [hcop.gcd_eq_one, mul_one]
  have hgcd₂ : Nat.gcd N ((N / q₂) * (b₂ : ZMod q₂).val) = N / q₂ := by
    have hNq₂ : N = (N / q₂) * q₂ := (Nat.div_mul_cancel hq₂).symm
    conv_lhs => arg 1; rw [hNq₂]
    rw [Nat.gcd_mul_left]
    have hcop : Nat.Coprime q₂ (b₂ : ZMod q₂).val := (ZMod.val_coe_unit_coprime b₂).symm
    rw [hcop.gcd_eq_one, mul_one]
  have hdiv_eq : N / q₁ = N / q₂ := by rw [← hgcd₁, ← hgcd₂, hnat]
  have hqeq : q₁ = q₂ := by
    have hm₁ := Nat.div_mul_cancel hq₁
    have hm₂ := Nat.div_mul_cancel hq₂
    rw [hdiv_eq] at hm₁
    have hdpos : 0 < N / q₂ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hq₂) (NeZero.pos q₂)
    exact mul_left_cancel₀ hdpos.ne' (hm₁.trans hm₂.symm)
  subst hqeq
  have hdpos : 0 < N / q₁ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hq₁) (NeZero.pos q₁)
  have hvaleq : (b₁ : ZMod q₁).val = (b₂ : ZMod q₁).val := mul_left_cancel₀ hdpos.ne' hnat
  exact ⟨rfl, hvaleq⟩

/-- Orthogonality of exact-conductor modes across divisors of `N`:
`⟨chiMode hq₁ b₁, chiMode hq₂ b₂⟩_N = N` iff `q₁ = q₂` and `b₁.val = b₂.val`, and `0` otherwise. -/
theorem innerN_chiMode_eq {N q₁ q₂ : ℕ} [NeZero N] [NeZero q₁] [NeZero q₂]
    (hq₁ : q₁ ∣ N) (hq₂ : q₂ ∣ N) (b₁ : (ZMod q₁)ˣ) (b₂ : (ZMod q₂)ˣ) :
    innerN N (chiMode hq₁ b₁) (chiMode hq₂ b₂) =
      if q₁ = q₂ then
        if (b₁ : ZMod q₁).val = (b₂ : ZMod q₂).val then (N : ℂ) else 0
      else 0 := by
  unfold innerN
  simp_rw [chiMode_eq_addCharMod_N hq₁ b₁, chiMode_eq_addCharMod_N hq₂ b₂,
    addCharMod_star, ← addCharMod_add]
  have hcomb : ∀ x : ZMod N,
      -((((N / q₁ : ℕ) * (b₁ : ZMod q₁).val : ℕ) : ZMod N) * x) +
        ((((N / q₂ : ℕ) * (b₂ : ZMod q₂).val : ℕ) : ZMod N) * x) =
      (((((N / q₂ : ℕ) * (b₂ : ZMod q₂).val : ℕ) : ZMod N) -
        (((N / q₁ : ℕ) * (b₁ : ZMod q₁).val : ℕ) : ZMod N)) * x) := by
    intro x; ring
  simp_rw [hcomb, sum_addCharMod_eq_ite]
  by_cases hsub :
      ((((N / q₂ : ℕ) * (b₂ : ZMod q₂).val : ℕ) : ZMod N) -
        (((N / q₁ : ℕ) * (b₁ : ZMod q₁).val : ℕ) : ZMod N)) = 0
  · have heq : (((N / q₁ : ℕ) * (b₁ : ZMod q₁).val : ℕ) : ZMod N) =
        (((N / q₂ : ℕ) * (b₂ : ZMod q₂).val : ℕ) : ZMod N) :=
      (sub_eq_zero.mp hsub).symm
    obtain ⟨hqeq, hveq⟩ := conductor_freq_inj hq₁ hq₂ b₁ b₂ heq
    subst hqeq
    simp [hveq]
  · simp only [hsub, ite_false]
    split_ifs with hq hb
    · subst hq
      exfalso
      apply hsub
      simp [hb]
    · rfl
    · rfl

/-- Exact inner product of two modes sharing the same conductor `q ∣ N`. -/
theorem innerN_chiMode_same {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N)
    (b₁ b₂ : (ZMod q)ˣ) :
    innerN N (chiMode hqN b₁) (chiMode hqN b₂) = if b₁ = b₂ then (N : ℂ) else 0 := by
  rw [innerN_chiMode_eq hqN hqN b₁ b₂]
  simp only [ite_true]
  by_cases hb : b₁ = b₂
  · subst hb; simp
  · have hval : (b₁ : ZMod q).val ≠ (b₂ : ZMod q).val := fun h =>
      hb (Units.ext (ZMod.val_injective q h))
    simp [hb, hval]

/-- Orthogonality implies linear independence of the exact-conductor basis `chiMode hqN`. -/
theorem linearIndependent_chiMode {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N) :
    LinearIndependent ℂ (chiMode hqN) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have hinner : innerN N (chiMode hqN b) (∑ u : (ZMod q)ˣ, c u • chiMode hqN u) = 0 := by
    rw [hc]
    simp [innerN]
  have hlin : innerN N (chiMode hqN b) (∑ u : (ZMod q)ˣ, c u • chiMode hqN u) =
      ∑ u : (ZMod q)ˣ, c u * innerN N (chiMode hqN b) (chiMode hqN u) := by
    unfold innerN
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hlin] at hinner
  simp_rw [innerN_chiMode_same hqN b] at hinner
  have hzero : c b * (N : ℂ) = 0 := by
    simpa [Finset.sum_ite_eq, Finset.mem_univ] using hinner
  exact (mul_eq_zero.mp hzero).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- Exact dimension `dim_ℂ H_q = φ(q)`. -/
theorem finrank_H_q {N q : ℕ} [NeZero N] [NeZero q] (hqN : q ∣ N) :
    Module.finrank ℂ (H_q hqN) = Nat.totient q := by
  unfold H_q
  rw [finrank_span_eq_card (linearIndependent_chiMode hqN)]
  exact ZMod.card_units_eq_totient q

/-- Exact `L²(ZMod N)` orthogonality and norm of Ramanujan sums:
`⟨c_{q₁}, c_{q₂}⟩_N = N * φ(q₁) * δ_{q₁, q₂}`. -/
theorem innerN_ramanujanSum {N q₁ q₂ : ℕ} [NeZero N] [NeZero q₁] [NeZero q₂]
    (hq₁ : q₁ ∣ N) (hq₂ : q₂ ∣ N) :
    innerN N (ramanujanSum hq₁) (ramanujanSum hq₂) =
      if q₁ = q₂ then (N : ℂ) * (Nat.totient q₁ : ℂ) else 0 := by
  have hswap :
      innerN N (ramanujanSum hq₁) (ramanujanSum hq₂) =
        ∑ b₁ : (ZMod q₁)ˣ, ∑ b₂ : (ZMod q₂)ˣ,
          innerN N (chiMode hq₁ b₁) (chiMode hq₂ b₂) := by
    calc
      innerN N (ramanujanSum hq₁) (ramanujanSum hq₂)
          = ∑ x : ZMod N, ∑ b₁ : (ZMod q₁)ˣ, ∑ b₂ : (ZMod q₂)ˣ,
              star (chiMode hq₁ b₁ x) * chiMode hq₂ b₂ x := by
            unfold innerN ramanujanSum
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [star_sum, Finset.sum_mul_sum]
      _ = ∑ b₁ : (ZMod q₁)ˣ, ∑ x : ZMod N, ∑ b₂ : (ZMod q₂)ˣ,
              star (chiMode hq₁ b₁ x) * chiMode hq₂ b₂ x := Finset.sum_comm
      _ = ∑ b₁ : (ZMod q₁)ˣ, ∑ b₂ : (ZMod q₂)ˣ,
              innerN N (chiMode hq₁ b₁) (chiMode hq₂ b₂) := by
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_comm]
            rfl
  rw [hswap]
  by_cases hq : q₁ = q₂
  · subst hq
    simp_rw [innerN_chiMode_same hq₁, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_comm]
  · rw [show (if q₁ = q₂ then (N : ℂ) * (Nat.totient q₁ : ℂ) else 0) = 0 from by simp [hq]]
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    rw [innerN_chiMode_eq hq₁ hq₂ b₁ b₂]
    simp [hq]

/-- **Phase-Loss Dimension Identity (II.3c)**: averaging onto superclass lines reduces
each `H_q` from dimension `φ(q)` to `1`, losing `∑_{q | N} (φ(q) - 1) = N - τ(N)` dimensions. -/
theorem phase_loss_dimension (N : ℕ) (_hN : 0 < N) :
    ∑ q ∈ N.divisors, (q.totient - 1) = N - N.divisors.card := by
  have hle : ∀ q ∈ N.divisors, 1 ≤ q.totient := fun q hq =>
    Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hq)
  have hsum := Nat.sum_totient N
  have hadd : (∑ q ∈ N.divisors, (q.totient - 1)) + N.divisors.card =
      ∑ q ∈ N.divisors, q.totient := by
    calc
      (∑ q ∈ N.divisors, (q.totient - 1)) + N.divisors.card
          = ∑ q ∈ N.divisors, ((q.totient - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ q ∈ N.divisors, q.totient := by
            refine Finset.sum_congr rfl fun q hq => Nat.sub_add_cancel (hle q hq)
  rw [hsum] at hadd
  omega

end FVLT.SuperclassConductor
