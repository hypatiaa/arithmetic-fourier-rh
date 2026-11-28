import OuterDensity
open private OuterDensity.scaled OuterDensity.mertens_limit OuterDensity.sign_limit OuterDensity.weighted_flip OuterDensity.partial_bound from OuterDensity

namespace PrimeFirst
open Finset Filter ArithmeticFunction OuterMatching OuterDensity
open scoped ArithmeticFunction.Moebius Topology
noncomputable section
def coeff (m n : ℕ) : ℝ := if n.Coprime m then (μ n : ℝ) else 0
def M (m : ℕ) := partialSum (coeff m)

private theorem m_bound (m t : ℕ) : |M m t| ≤ t := by
  apply OuterDensity.partial_bound
  intro n
  unfold coeff
  split_ifs
  · exact_mod_cast abs_moebius_le_one (n:=n)
  · norm_num

private theorem omit_prime {p m : ℕ} (hp : p.Prime) (hc : p.Coprime m) (t : ℕ) :
    M (m*p) t = M m t + M (m*p) (t/p) := by
  have img : ((Icc 1 t).filter fun n => p ∣ n) =
      (Icc 1 (t/p)).image (fun k => p*k) := by
    ext1 n
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨h1,ht⟩,k,rfl⟩
      exact ⟨k,⟨Nat.pos_of_mul_pos_left h1,(Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using ht)⟩,rfl⟩
    · rintro ⟨k,⟨hk,hk'⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hp.pos hk,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hk'⟩,dvd_mul_right ..⟩
  have drop (k : ℕ) : coeff m (p*k) = - coeff (m*p) k := by
    by_cases hd : p ∣ k
    · have hsq : ¬ Squarefree (p*k) := fun hs => (Nat.squarefree_iff_prime_squarefree.mp hs p hp)
          (by obtain ⟨j,rfl⟩ := hd; exact ⟨j,by ring⟩)
      have hnc : ¬ k.Coprime p := fun h => (hp.coprime_iff_not_dvd.mp h.symm) hd
      simp [coeff,moebius_eq_zero_of_not_squarefree hsq,Nat.coprime_mul_iff_right,hnc]
    · have cop := hp.coprime_iff_not_dvd.mpr hd
      simp only [coeff,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_left,
        isMultiplicative_moebius.2 cop,moebius_apply_prime hp,neg_one_mul,Int.cast_neg]
      have hk := cop.symm
      split_ifs <;> simp_all
  have he : (∑ n ∈ (Icc 1 t).filter (fun n => p ∣ n),coeff m n) = - M (m*p) (t/p) := by
    rw [img,sum_image (show Function.Injective (fun n : ℕ => p*n) from
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h).injOn]
    simp only [drop,sum_neg_distrib,M,partialSum]
  have hnew : (∑ n ∈ (Icc 1 t).filter (fun n => ¬ p ∣ n),coeff m n) = M (m*p) t := by
    rw [sum_filter]
    apply sum_congr rfl
    intro k _
    have eqv : k.Coprime p ↔ ¬ p ∣ k := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    simp only [coeff,Nat.coprime_mul_iff_right,eqv]
    split_ifs <;> tauto
  have hh := sum_filter_add_sum_filter_not (Icc 1 t) (fun n => p ∣ n) (coeff m)
  rw [he,hnew] at hh
  change _ = M m t at hh
  linarith

private theorem m_limit_step {p m : ℕ} (hp : p.Prime) (hc : p.Coprime m)
    (hm : Tendsto (fun t : ℕ => M m t /t) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => M (m*p) t/t) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hm (ε/4) (by positivity)
  have hrec (t : ℕ) : |M (m*p) t| ≤ (ε/2)*t + N := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases hsmall : t<N ∨ t=0
      · have := m_bound (m*p) t
        have hle : (t:ℝ)≤N := by exact_mod_cast (show t≤N by omega)
        nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) t)]
      · have ht : 0<t := by omega
        have hdiv := Nat.div_lt_self ht hp.one_lt
        have i := ih (t/p) hdiv
        have hi := hN t (by omega)
        change dist (M m t /t) 0 < _ at hi
        rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (Nat.cast_pos.mpr ht : (0:ℝ)<t),div_lt_iff₀ (Nat.cast_pos.mpr ht)] at hi
        have hhalf : ((t/p:ℕ):ℝ)*2≤t := by
          exact_mod_cast (Nat.mul_le_mul_left (t/p) hp.two_le).trans (Nat.div_mul_le_self t p)
        rw [omit_prime hp hc]
        exact (abs_add_le ..).trans (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hhalf)])
  obtain ⟨L,hL⟩ := exists_nat_gt ((2*N:ℝ)/ε)
  refine ⟨max 1 L,fun t ht => ?_⟩
  have ht' : (0:ℝ)<t := by exact_mod_cast (le_max_left 1 L).trans ht
  have hl : (L:ℝ)≤t := by exact_mod_cast (le_max_right 1 L).trans ht
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos ht',div_lt_iff₀ ht']
  have hh := (div_lt_iff₀ he).mp (hL.trans_le hl)
  linarith [hrec t]

def side (m t : ℕ) (s : ℤ) := (Icc 1 t).filter (fun n => n.Coprime m ∧ μ n=s)
def shell (m t : ℕ) (s : ℤ) := side m t s \ side m (t/2) s
def block (m p t : ℕ) (s : ℤ) := shell m t s \ shell (m*p) t s
def slots (m p t : ℕ) := min (block m p t 1).card (block m p t (-1)).card
def reserve (t : ℕ) := slots 2 3 t + slots 6 5 t

private theorem side_count {s : ℤ} (hs : s=1 ∨ s= -1) (m t : ℕ) :
    2*((side m t s).card:ℝ) = AtlasPairs.count m t + s*M m t := by
  simp only [side,AtlasPairs.count,Nat.floor_natCast,M,partialSum]
  rw [card_filter]
  push_cast
  rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  have hm := abs_le.mp (abs_moebius_le_one (n:=n))
  have hr : μ n = -1 ∨ μ n=0 ∨ μ n=1 := by omega
  rcases hs with rfl|rfl <;> rcases hr with h|h|h <;> by_cases hc : n.Coprime m <;> simp [h,hc,coeff] <;> split_ifs <;> norm_num

private theorem square_limit (m : ℕ) (hm : 0 < m) :
    Tendsto (fun t : ℕ => AtlasPairs.count m t/t) atTop (𝓝 (AtlasPairs.density m)) := by
  let C : ℝ := 12*2^m.primeFactors.card
  have sq : Tendsto (fun t : ℕ => (Real.sqrt (t:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g:=fun t : ℕ => C*(Real.sqrt (t:ℝ))⁻¹) _ (by simpa using sq.const_mul C)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hs := Real.sqrt_pos.mpr ht'
  have h := AtlasPairs.uniform_squarefree m hm (t:ℝ) (by exact_mod_cast ht)
  have id : AtlasPairs.count m t/t - AtlasPairs.density m =
      (AtlasPairs.count m t - (t:ℝ)*AtlasPairs.density m)/t := by field_simp
  rw [Real.norm_eq_abs,id,abs_div,abs_of_pos ht',div_le_iff₀ ht']
  calc
    _ ≤ C*Real.sqrt (t:ℝ) := h
    _ = _ := by field_simp; rw [Real.sq_sqrt ht'.le]

private theorem side_limit (m : ℕ) (hm : 0 < m) (s : ℤ) (hs : s=1 ∨ s= -1)
    (hM : Tendsto (fun t : ℕ => M m t/t) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => ((side m t s).card:ℝ)/t) atTop (𝓝 (AtlasPairs.density m/2)) := by
  have h := ((square_limit m hm).add (hM.const_mul (s:ℝ))).div_const 2
  convert h using 1
  · ext t
    have he := side_count hs m t
    rw [show ((side m t s).card:ℝ) = (AtlasPairs.count m t + s*M m t)/2 by linarith]
    ring
  · ring

private theorem mem_shell (m t n : ℕ) (s : ℤ) :
    n ∈ shell m t s ↔ t/2<n ∧ n≤t ∧ n.Coprime m ∧ μ n=s := by
  simp only [shell,side,Finset.mem_sdiff,mem_filter,mem_Icc]; omega

private theorem mem_block (m p t n : ℕ) (s : ℤ) (hp : p.Prime) :
    n ∈ block m p t s ↔ n ∈ shell m t s ∧ p ∣ n := by
  simp only [block,Finset.mem_sdiff,mem_shell,Nat.coprime_mul_iff_right]
  rw [show n.Coprime p ↔ ¬ p ∣ n from Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
  tauto

private theorem shell_limit (m : ℕ) (hm : 0 < m) (s : ℤ) (hs : s=1 ∨ s= -1)
    (hM : Tendsto (fun t : ℕ => M m t/t) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => ((shell m t s).card:ℝ)/t) atTop (𝓝 (AtlasPairs.density m/4)) := by
  have h := side_limit m hm s hs hM
  have h' := h.sub (OuterDensity.scaled h 2 (by decide))
  convert h' using 1
  · ext t
    have inc : side m (t/2) s ⊆ side m t s := by
      intro n hn; simp only [side,mem_filter,mem_Icc] at hn ⊢; omega
    simp only [shell,card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc),sub_div]
  · ring

private theorem slots_limit {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hM : Tendsto (fun t : ℕ => M m t/t) atTop (𝓝 0))
    (hMp : Tendsto (fun t : ℕ => M (m*p) t/t) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => (slots m p t:ℝ)/t) atTop (𝓝 ((AtlasPairs.density m-AtlasPairs.density (m*p))/4)) := by
  have band (s : ℤ) (hs : s=1 ∨ s= -1) :
      Tendsto (fun t : ℕ => ((block m p t s).card:ℝ)/t) atTop (𝓝 ((AtlasPairs.density m-AtlasPairs.density (m*p))/4)) := by
    have h := (shell_limit m hm s hs hM).sub (shell_limit (m*p) (Nat.mul_pos hm hp.pos) s hs hMp)
    convert h using 1
    · ext t
      have inc : shell (m*p) t s ⊆ shell m t s := by
        intro n hn; simp only [mem_shell,Nat.coprime_mul_iff_right] at hn ⊢; tauto
      simp only [block,card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc),sub_div]
    · ring
  have hb := (band 1 (Or.inl rfl)).min (band (-1) (Or.inr rfl))
  simp only [min_self] at hb
  apply hb.congr
  intro t
  simp [slots,min_div_div_right (Nat.cast_nonneg t)]

theorem reserve_density :
    Tendsto (fun t : ℕ => (reserve t : ℝ)/t) atTop (𝓝 (3/(8*Real.pi^2))) := by
  have h1 : Tendsto (fun t : ℕ => M 1 t/t) atTop (𝓝 0) := by
    have e : coeff 1 = fun n => (μ n : ℝ) := by funext n; simp [coeff]
    simpa only [M,e] using OuterDensity.mertens_limit
  have h2 := m_limit_step Nat.prime_two (by decide : Nat.Coprime 2 1) h1
  have h6 := m_limit_step Nat.prime_three (by decide : Nat.Coprime 3 2) h2
  have h30 := m_limit_step (by decide : Nat.Prime 5) (by decide : Nat.Coprime 5 6) h6
  have lim := (slots_limit (by decide : 0<2) Nat.prime_three h2 h6).add
    (slots_limit (by decide : 0<6) (by decide : Nat.Prime 5) h6 h30)
  convert lim using 1
  · ext t; simp [reserve,add_div]
  · have h30f : (30:ℕ).primeFactors = {2,3,5} := by
      rw [show 30=2*(3*5) by decide,Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,Nat.prime_three.primeFactors,
        (by decide : Nat.Prime 5).primeFactors]; decide
    norm_num [AtlasPairs.density,h30f,Nat.prime_two.primeFactors,show 6*5=30 by decide]
    ring

/-- The first min(card+,card-) indices on either side, with no repeated endpoint. -/
def endpoint (B : Finset ℕ) {L : ℕ} (h : L≤B.card) (i : Fin L) : B :=
  B.equivFin.symm (i.castLE h)

theorem endpoint_injective (B : Finset ℕ) {L : ℕ} (h : L≤B.card) :
    Function.Injective (fun i : Fin L => (endpoint B h i : ℕ)) := by
  intro i j he
  have := B.equivFin.symm.injective (Subtype.ext he)
  exact Fin.ext (congrArg (fun z : Fin B.card => z.val) this)

theorem bucket_edges (m p t : ℕ) (hp : p.Prime) :
    ∃ a b : Fin (slots m p t) → ℕ, Function.Injective a ∧ Function.Injective b ∧
      ∀ i, a i ∈ block m p t 1 ∧ b i ∈ block m p t (-1) ∧ p ∣ a i ∧ p ∣ b i ∧ ¬(b i).Prime := by
  let A := block m p t 1
  let B := block m p t (-1)
  have ha : slots m p t ≤ A.card := min_le_left .. 
  have hb : slots m p t ≤ B.card := min_le_right ..
  refine ⟨fun i => endpoint A ha i,fun i => endpoint B hb i,endpoint_injective ..,endpoint_injective ..,?_⟩
  intro i
  have a := (endpoint A ha i).property
  have b := (endpoint B hb i).property
  have h := (mem_block m p t _ 1 hp).mp a
  have j := (mem_block m p t _ (-1) hp).mp b
  obtain ⟨a1,a2,_,sa⟩ := (mem_shell ..).mp h.1
  obtain ⟨b1,b2,_,sb⟩ := (mem_shell ..).mp j.1
  refine ⟨a,b,h.2,j.2,fun prime => ?_⟩
  change Nat.Prime (endpoint B hb i : ℕ) at prime
  have eq := prime_isolated prime ⟨by omega,b2⟩ ⟨by omega,a2⟩ hp.one_lt j.2 h.2
  rw [eq] at sb
  omega

theorem separate_buckets {t n : ℕ} {u v : ℤ} (h : n ∈ block 2 3 t u) :
    n ∉ block 6 5 t v := by
  intro hb
  have a := ((mem_block 2 3 t n u Nat.prime_three).mp h).2
  have b := ((mem_shell ..).mp ((mem_block 6 5 t n v (by decide : Nat.Prime 5)).mp hb).1).2.2.1
  have h3 : n.Coprime 3 := (Nat.coprime_mul_iff_right.mp (show n.Coprime (2*3) from b)).2
  exact (Nat.prime_three.coprime_iff_not_dvd.mp h3.symm) a

/-- Unit cell i occupied by a prefix of length x; order the funded ends identically. -/
def cell (i : ℕ) (x : ℝ) := min (i+1:ℝ) x - min (i:ℝ) x

theorem cell_bounds (i : ℕ) (x : ℝ) : 0 ≤ cell i x ∧ cell i x ≤ 1 := by
  simp only [cell,min_def]
  constructor <;> split_ifs <;> linarith

private theorem cell_mono (i : ℕ) : Monotone (cell i) := by
  intro x y h
  unfold cell
  simp only [min_def]
  split_ifs <;> linarith

theorem cell_sum (K : ℕ) (x : ℝ) (hx : 0≤x) :
    ∑ i ∈ range K, cell i x = min (K:ℝ) x := by
  induction K with
  | zero => simp [min_eq_left hx]
  | succ k ih =>
    rw [sum_range_succ,ih,cell,Nat.cast_succ]; ring

theorem matched_cells (K : ℕ) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    ∑ i ∈ range K, min (cell i x) (cell i y) = min (K:ℝ) (min x y) := by
  rcases le_total x y with h|h
  · simp only [min_eq_left h,min_eq_left (cell_mono _ h),cell_sum K x hx]
  · simp only [min_eq_right h,min_eq_right (cell_mono _ h),cell_sum K y hy]

/-- Unpaired roots receive inner payments first. Reserved pairs use identical order on
each sign, so the opposite outer capacities left in cell i overlap by their minimum. -/
def unpaidPositive (t : ℕ) : ℝ :=
  let D := max 0 (demand t : ℝ)
  let E := max 0 (reverseDemand t : ℝ)
  D - ∑ i ∈ range (reserve t), min (cell i D) (cell i E)

theorem exact_unpaid (t : ℕ) :
    unpaidPositive t = max 0 (demand t : ℝ) -
      min (reserve t : ℝ) (min (max 0 (demand t : ℝ)) (max 0 (reverseDemand t : ℝ))) := by
  dsimp only [unpaidPositive]
  rw [matched_cells _ _ _ (le_max_left ..) (le_max_left ..)]

theorem eventual_capacity :
    ∀ᶠ t : ℕ in atTop, 0 < (demand t : ℝ) ∧ 0 < (reverseDemand t : ℝ) ∧
      (demand t : ℝ) < reserve t ∧ (reverseDemand t : ℝ) < reserve t := by
  have hs := OuterDensity.sign_limit
  have hd := unconditional_deficit_density
  have he : Tendsto (fun t : ℕ => (reverseDemand t : ℝ)/t) atTop (𝓝 (2/Real.pi^2-1/6)) := by
    have h := hd.sub hs
    simp only [sub_zero] at h
    apply h.congr
    intro t
    rw [← sub_div,← signed_deficits]; push_cast; ring
  have pi_lo : 39/4 < Real.pi^2 := by
    nlinarith [Real.pi_gt_d2,Real.pi_pos,mul_pos (sub_pos.mpr Real.pi_gt_d2) (show 0<3.14+Real.pi by positivity)]
  have pi_hi : Real.pi^2 < 10 := by
    nlinarith [Real.pi_lt_d2,Real.pi_pos,mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0<3.15+Real.pi by positivity)]
  have hpos : 0 < 2/Real.pi^2-1/6 := by
    rw [sub_pos,lt_div_iff₀ (by positivity)]; linarith
  have hgap : 2/Real.pi^2-1/6 < 3/(8*Real.pi^2) := by
    field_simp; linarith
  filter_upwards [(tendsto_order.mp hd).1 _ hpos,(tendsto_order.mp he).1 _ hpos,
    (tendsto_order.mp (reserve_density.sub hd)).1 0 (sub_pos.mpr hgap),(tendsto_order.mp (reserve_density.sub he)).1 0 (sub_pos.mpr hgap),
    eventually_ge_atTop (1:ℕ)] with t h1 h2 h3 h4 ht
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  replace h3 := sub_pos.mp h3
  replace h4 := sub_pos.mp h4
  exact ⟨(div_pos_iff_of_pos_right ht').mp h1,(div_pos_iff_of_pos_right ht').mp h2,
    (div_lt_div_iff_of_pos_right ht').mp h3,(div_lt_div_iff_of_pos_right ht').mp h4⟩

theorem eventual_exact_surplus :
    ∀ᶠ t : ℕ in atTop, unpaidPositive t = max 0 (signedRow t : ℝ) := by
  filter_upwards [eventual_capacity] with t ht
  obtain ⟨hp,hn,hk,_⟩ := ht
  rw [exact_unpaid,max_eq_right hp.le,max_eq_right hn.le,min_eq_right ((min_le_left ..).trans hk.le),
      ← signed_deficits]
  push_cast
  rcases le_total (demand t : ℝ) (reverseDemand t : ℝ) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

theorem unpaid_sublinear :
    Tendsto (fun t : ℕ => unpaidPositive t/t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:= (0:ℝ))).max OuterDensity.sign_limit
  simp only [max_self] at h
  apply h.congr'
  filter_upwards [eventual_exact_surplus] with t ht
  rw [ht,← max_div_div_right (Nat.cast_nonneg t)]
  simp

def primes (t : ℕ) := (shell 2 t (-1)).filter Nat.Prime

private theorem allocated_sub (m p t : ℕ) (hp : p.Prime) :
    slots m p t ≤ ((block m p t (-1)).filter (fun n => ¬Nat.Prime n)).card := by
  obtain ⟨a,b,_,hb,hed⟩ := bucket_edges m p t hp
  have h : (univ.image b) ⊆ (block m p t (-1)).filter (fun n => ¬Nat.Prime n) := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨(hed i).2.1,(hed i).2.2.2.2⟩
  simpa [card_image_of_injective _ hb] using card_le_card h

theorem unreserved_primes (t : ℕ) :
    (primes t).card + reserve t ≤ (shell 2 t (-1)).card := by
  let A := (block 2 3 t (-1)).filter (fun n => ¬Nat.Prime n)
  let B := (block 6 5 t (-1)).filter (fun n => ¬Nat.Prime n)
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    separate_buckets (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have inc : A ∪ B ⊆ (shell 2 t (-1)).filter (fun n => ¬Nat.Prime n) := by
    intro n hn
    rcases mem_union.mp hn with h|h
    · obtain ⟨hb,hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨((mem_block _ _ _ _ _ Nat.prime_three).mp hb).1,hp⟩
    · obtain ⟨hb,hp⟩ := mem_filter.mp h
      obtain ⟨h1,h2,h6,hs⟩ := (mem_shell ..).mp ((mem_block 6 5 t n (-1) (by decide)).mp hb).1
      exact mem_filter.mpr ⟨(mem_shell ..).mpr ⟨h1,h2,(Nat.coprime_mul_iff_right.mp
        (show n.Coprime (2*3) from h6)).1,hs⟩,hp⟩
  have c := card_le_card inc
  rw [card_union_of_disjoint dis] at c
  have a : slots 2 3 t ≤ A.card := allocated_sub 2 3 t Nat.prime_three
  have b : slots 6 5 t ≤ B.card := allocated_sub 6 5 t (by decide)
  have e := Finset.card_filter_add_card_filter_not (s:=shell 2 t (-1)) Nat.Prime
  unfold primes reserve
  omega

theorem outer_side_mass (t : ℕ) (s : ℤ) :
    part t s true = ((shell 2 t s).card : ℚ) := by
  have eqv : (roots t).filter (fun n => μ n = s ∧ t<2*n) = shell 2 t s := by
    ext1 n
    simp only [mem_filter,roots,mem_Icc,mem_shell,Nat.coprime_two_right,Nat.odd_iff]
    omega
  rw [← eqv,card_filter]
  push_cast
  unfold part
  apply sum_congr rfl
  intro n hn
  have hh := (mem_Icc.mp (mem_filter.mp hn).1).2
  by_cases ho : t<2*n
  · simp [ho,outer_unit (t:=t) (q:=n) ⟨ho,hh⟩]
  · simp [ho]

/-- The positive inner mass covers the entire prime-first queue eventually. -/
theorem eventually_pays_primes :
    ∀ᶠ t : ℕ in atTop, ((primes t).card : ℚ) ≤ part t 1 false := by
  filter_upwards [eventual_capacity] with t h
  have hi : reverseDemand t < (reserve t : ℚ) := by exact_mod_cast h.2.2.2
  rw [reverseDemand,outer_side_mass] at hi
  have hu : ((primes t).card : ℚ) + reserve t ≤ (shell 2 t (-1)).card := by
    exact_mod_cast unreserved_primes t
  linarith

private theorem mertens_global :
    ∃ a C : ℝ, 0<a ∧ a≤1/2 ∧ 0≤C ∧ ∀ n : ℕ,
     |partialSum (fun k => (μ k : ℝ)) n| * Real.exp (a*Real.sqrt (Real.log n)) ≤ C*n := by
  obtain ⟨α,B,hα,hB,hM⟩ := RHConnections.FinitePerron.quantitative_natural_mertens
  let a := min α (1/2)
  let C := max B (Real.exp 1)
  have ha : 0 < a := lt_min hα (by norm_num)
  have hb : a≤1/2 := min_le_right .. 
  have hc : Real.exp 1 ≤ C := le_max_right ..
  refine ⟨a,C,ha,hb,(Real.exp_pos 1).le.trans hc,fun n => ?_⟩
  have h₀ : 0≤(n:ℝ) := by positivity
  by_cases hn : Real.exp 1 ≤ (n:ℝ)
  · have h := hM n hn
    change |partialSum (fun k => (μ k:ℝ)) n| ≤ _ at h
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (a*Real.sqrt (Real.log n))).le
    apply hh.trans
    rw [mul_assoc,← Real.exp_add]
    have he : Real.exp (-α * Real.sqrt (Real.log n)+a*Real.sqrt (Real.log n))≤1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [mul_le_mul_of_nonneg_right (show a≤α from min_le_left ..) (Real.sqrt_nonneg (Real.log n))]
    calc _ ≤ B*n := mul_le_of_le_one_right (mul_nonneg hB h₀) he
         _ ≤ C*n := mul_le_mul_of_nonneg_right (le_max_left ..) h₀
  · have small := OuterDensity.partial_bound (fun k => (μ k:ℝ)) (fun k => by exact_mod_cast abs_moebius_le_one (n:=k)) n
    have hlog : Real.log n ≤ 1 := by
      rcases eq_or_lt_of_le h₀ with hn0|hn0
      · rw [← hn0,Real.log_zero]; norm_num
      · exact (Real.log_le_iff_le_exp hn0).mpr (le_of_lt (lt_of_not_ge hn))
    have hs : Real.sqrt (Real.log n) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
    have he : Real.exp (a*Real.sqrt (Real.log n))≤C := (Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hs ha.le])).trans hc
    exact (mul_le_mul small he (Real.exp_pos _).le h₀).trans_eq (mul_comm ..)

private theorem decay_factor (t k : ℕ) (hk : 1≤k) (hkt : k≤t)
    (a : ℝ) (ha : 0≤a) (ha' : a≤1/2) :
    Real.exp (a*Real.sqrt (Real.log t)) ≤
      Real.exp (a*Real.sqrt (Real.log (t/k : ℕ)))*Real.exp 1*(k:ℝ)^(1/2:ℝ) := by
  let n := t/k
  have hn : 0<n := Nat.div_pos hkt hk
  have kpos : (0:ℝ)<k := by exact_mod_cast hk
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have tp : (0:ℝ)<t := by exact_mod_cast (hk.trans hkt)
  have hprod : (t:ℝ) ≤ 2*n*k := by
    have div := Nat.div_add_mod t k
    have hr := Nat.mod_lt t (show 0<k from hk)
    have hle : t ≤ 2*n*k := by
      have hkn : k ≤ k*(t/k) := by simpa [n] using (Nat.mul_le_mul_left k hn)
      dsimp [n]; nlinarith
    exact_mod_cast hle
  have hlog := Real.log_le_log tp hprod
  rw [Real.log_mul (by positivity) kpos.ne',Real.log_mul (by norm_num) npos.ne'] at hlog
  have lk := Real.log_nonneg (by exact_mod_cast hk : (1:ℝ)≤k)
  have ln := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ)≤n)
  have lt₀ := Real.log_nonneg (by exact_mod_cast hk.trans hkt : (1:ℝ)≤t)
  have hroot : Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log n)+1+Real.log k := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt ln,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
        Real.sqrt_nonneg (Real.log n),sq_nonneg (Real.log k),
        mul_nonneg (Real.sqrt_nonneg (Real.log n)) lk]
  rw [Real.rpow_def_of_pos kpos,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change _ ≤ _ * Real.sqrt (Real.log n) + 1 + _
  nlinarith [mul_le_mul_of_nonneg_left hroot ha,mul_le_mul_of_nonneg_right ha' lk]

/-- The harmonic row inherits a classical zero-free-region bound; all constants are
independent of the natural cutoff. -/
theorem signed_decay :
    ∃ a C : ℝ, 0<a ∧ 0≤C ∧ ∀ t : ℕ, |(signedRow t:ℝ)| ≤
        C*t*Real.exp (-a*Real.sqrt (Real.log t)) := by
  obtain ⟨a,B,ha,ha',hB,hM⟩ := mertens_global
  let f := fun k : ℕ => (μ k : ℝ)
  let g := fun k : ℕ => 1/(k:ℝ)^(3/2:ℝ)
  have hg : Summable g := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have gpos (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  refine ⟨a,B*Real.exp 1*(∑' k,g k),ha,mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) (tsum_nonneg gpos),?_⟩
  intro t
  have eqv : (signedRow t:ℝ) = ∑ k ∈ Icc 1 t,partialSum f (t/k)/k := by
    rw [← OuterDensity.weighted_flip,← harmonic_row]; simp [weighted,f]
  let E := Real.exp (a*Real.sqrt (Real.log t))
  have bound (k : ℕ) (hk : k∈Icc 1 t) :
      |partialSum f (t/k)/(k:ℝ)| * E ≤ (B*Real.exp 1*t)*g k := by
    obtain ⟨hk,hkt⟩ := mem_Icc.mp hk
    have hp : (0:ℝ)<k := by exact_mod_cast hk
    have hn : (↑(t/k):ℝ)*k≤t := by exact_mod_cast Nat.div_mul_le_self t k
    have hf := decay_factor t k hk hkt a ha.le ha'
    have hq := hM (t/k)
    have id : (k:ℝ)^(1/2:ℝ) / k / k = g k := by
      dsimp only [g]
      rw [← Real.rpow_sub_one hp.ne',← Real.rpow_sub_one hp.ne',show (1/2:ℝ)-1-1 = -(3/2) by norm_num,
        Real.rpow_neg hp.le,one_div]
    rw [abs_div,abs_of_pos hp]
    calc
      _ ≤ (|partialSum f (t/k)|/k)*(Real.exp (a*Real.sqrt (Real.log (t/k:ℕ)))*Real.exp 1*(k:ℝ)^(1/2:ℝ)) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (|partialSum f (t/k)| * Real.exp (a*Real.sqrt (Real.log (t/k:ℕ))))*
          (Real.exp 1*(k:ℝ)^(1/2:ℝ)/k) := by ring
      _ ≤ (B*((t/k:ℕ):ℝ))*(Real.exp 1*(k:ℝ)^(1/2:ℝ)/k) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ (B*((t:ℝ)/k))*(Real.exp 1*(k:ℝ)^(1/2:ℝ)/k) := by
        gcongr; exact (le_div_iff₀ hp).mpr hn
      _ = _ := by rw [← id]; ring
  have sumle := (Finset.abs_sum_le_sum_abs (fun k => partialSum f (t/k)/k) (Icc 1 t))
  have he : |∑ k ∈ Icc 1 t,partialSum f (t/k)/(k:ℝ)| * E ≤ ∑ k ∈ Icc 1 t, B*Real.exp 1*t*g k :=
    (mul_le_mul_of_nonneg_right sumle (Real.exp_pos _).le).trans
      (by rw [sum_mul]; exact sum_le_sum bound)
  have tot := hg.sum_le_tsum (Icc 1 t) (fun k _ => gpos k)
  rw [eqv,show -a*Real.sqrt (Real.log t) = -(a*Real.sqrt (Real.log t)) by ring,Real.exp_neg,
    ← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  calc _ ≤ ∑ k ∈ Icc 1 t, B*Real.exp 1*t*g k := he
       _ = _ := (mul_sum ..).symm
       _ ≤ _ := (mul_le_mul_of_nonneg_left tot (by positivity : 0 ≤ B*Real.exp 1*t)).trans_eq (by ring)

/-- Positive mass left after paying a prime queue of unit entries in priority order. -/
theorem unpaid_prime_weight (t : ℕ) :
    OuterMatching.unpaid ((primes t).card : ℚ) [part t 1 false] =
      max 0 (((primes t).card : ℚ) - part t 1 false) := by
  have h : 0 ≤ part t 1 false := by
    unfold part
    apply sum_nonneg
    intro n _
    split_ifs
    · exact credit_nonneg t n
    · rfl
  simpa using OuterMatching.unpaid_exact [part t 1 false] ((primes t).card : ℚ)
    (by positivity) (by simpa using h)

private theorem unpaid_le_cutoff (t : ℕ) : unpaidPositive t ≤ t := by
  have hI : 0 ≤ part t (-1) false := by
    unfold part
    apply sum_nonneg
    intro n _
    split_ifs
    · exact credit_nonneg t n
    · rfl
  have inc : shell 2 t 1 ⊆ Icc 1 t := by
    intro n hn
    obtain ⟨h1,h2,_,_⟩ := (mem_shell ..).mp hn
    exact mem_Icc.mpr ⟨by omega,h2⟩
  have hc : (shell 2 t 1).card ≤ t := by simpa using card_le_card inc
  have hd : demand t ≤ (t:ℚ) := by
    rw [demand,outer_side_mass]; linarith [show ((shell 2 t 1).card:ℚ) ≤ t by exact_mod_cast hc]
  rw [exact_unpaid]
  have hnon : 0 ≤ min (reserve t : ℝ) (min (max 0 (demand t:ℝ)) (max 0 (reverseDemand t:ℝ))) :=
    le_min (by positivity) (le_min (le_max_left ..) (le_max_left ..))
  exact (sub_le_self _ hnon).trans (max_le (Nat.cast_nonneg t) (by exact_mod_cast hd))

theorem unpaid_bound_without_RH :
    ∃ a C : ℝ, 0<a ∧ 0≤C ∧ ∀ t : ℕ, unpaidPositive t ≤
      C*t*Real.exp (-a*Real.sqrt (Real.log t)) := by
  obtain ⟨a,B,ha,hB,hb⟩ := signed_decay
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventual_exact_surplus
  let E := fun (n : ℕ) => Real.exp (a*Real.sqrt (Real.log n))
  let C := max B (∑ n ∈ range N, E n)
  have hBC : B≤C := le_max_left ..
  refine ⟨a,C,ha,hB.trans hBC,fun t => ?_⟩
  by_cases ht : N≤t
  · rw [hN t ht]
    apply (max_le (abs_nonneg _) (le_abs_self _)).trans
    exact (hb t).trans (by gcongr)
  · have sm : E t ≤ ∑ n ∈ range N,E n :=
      single_le_sum (f:=E) (fun n _ => (Real.exp_pos (a*Real.sqrt (Real.log n))).le) (show t ∈ range N from mem_range.mpr (lt_of_not_ge ht))
    have htC : E t ≤ C := sm.trans (le_max_right ..)
    rw [show -a*Real.sqrt (Real.log t) = -(a*Real.sqrt (Real.log t)) by ring,
      Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (unpaid_le_cutoff t) (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_left htC (Nat.cast_nonneg t)).trans_eq (mul_comm ..))

theorem slots_fit (t : ℕ) (s : ℤ) (hs : s=1 ∨ s= -1) :
    reserve t ≤ (shell 2 t s).card := by
  let A := block 2 3 t s
  let B := block 6 5 t s
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb => separate_buckets ha hb
  have inc : A ∪ B ⊆ shell 2 t s := by
    intro n hn
    rcases mem_union.mp hn with h|h
    · exact ((mem_block _ _ _ _ _ Nat.prime_three).mp h).1
    · obtain ⟨h1,h2,h6,hm⟩ := (mem_shell ..).mp ((mem_block 6 5 t n s (by decide)).mp h).1
      exact (mem_shell ..).mpr ⟨h1,h2,(Nat.coprime_mul_iff_right.mp (show n.Coprime (2*3) from h6)).1,hm⟩
  have hc := card_le_card inc
  rw [card_union_of_disjoint dis] at hc
  apply le_trans _ hc
  rcases hs with rfl|rfl
  · exact Nat.add_le_add (min_le_left ..) (min_le_left ..)
  · exact Nat.add_le_add (min_le_right ..) (min_le_right ..)

/-- After spending inner credit C on the A-K unreserved units, this much of the
K reserved units remains. Fractional last payments are allowed. -/
def reservedLeft (A K C : ℝ) := K - min K (max 0 (C-(A-K)))

theorem reserved_left_exact {A K C : ℝ} (hK : 0≤K) :
    reservedLeft A K C = min K (max 0 (A-C)) := by
  unfold reservedLeft
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem prime_first_routing (t : ℕ) :
    let K : ℝ := reserve t
    let A : ℝ := part t 1 true
    let B : ℝ := part t (-1) true
    let x := reservedLeft A K (part t (-1) false)
    let y := reservedLeft B K (part t 1 false)
    unpaidPositive t = max 0 (demand t:ℝ) -
        ∑ i ∈ range (reserve t), min (cell i x) (cell i y) := by
  dsimp only
  simp only [reserved_left_exact (Nat.cast_nonneg (reserve t))]
  have h (z : ℝ) : 0 ≤ min (reserve t:ℝ) (max 0 z) := le_min (Nat.cast_nonneg _) (le_max_left ..)
  rw [matched_cells _ _ _ (h _) (h _),exact_unpaid]
  simp only [demand,reverseDemand,Rat.cast_sub]
  congr 1
  have dup (u v : ℝ) : min u (min u v) = min u v := min_eq_right (min_le_left ..)
  simp only [min_assoc,min_left_comm,dup]

#print axioms reserve_density
#print axioms endpoint_injective
#print axioms bucket_edges
#print axioms separate_buckets
#print axioms cell_bounds
#print axioms cell_sum
#print axioms matched_cells
#print axioms exact_unpaid
#print axioms eventual_capacity
#print axioms eventual_exact_surplus
#print axioms unpaid_sublinear
#print axioms unreserved_primes
#print axioms outer_side_mass
#print axioms eventually_pays_primes
#print axioms signed_decay
#print axioms unpaid_prime_weight
#print axioms unpaid_bound_without_RH
#print axioms slots_fit
#print axioms reserved_left_exact
#print axioms prime_first_routing

end

end PrimeFirst
