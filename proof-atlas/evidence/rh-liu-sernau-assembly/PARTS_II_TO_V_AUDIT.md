# Deep Mathematical Audit of Baiying Liu (`arXiv:2611.38136v1`, 27 Nov 2026), Parts II–V & Appendices A–E

**Audit Target:** Baiying Liu, *On a complete written proof of the Riemann Hypothesis* (`arXiv:2611.38136v1`, 27 Nov 2026; 603 pages), following Sernau `[65]` and Alpöge `[3]`.  
**Scope:** Parts II–V (`pp. 65–546`, together with the Part I bridge in `§4–8`, `pp. 24–64`, Part VI closure in `§46–47`, `pp. 546–550`, and `Appendices A–E`, `pp. 551–598`).  
**Attribution:** Credit is due to `saphir`, Baiying Liu (`arXiv:2611.38136v1`), Sernau `[65]`, and Alpöge `[3]`.

---

## Epistemic Layer Legend

Throughout this audit, every finding is explicitly separated into four epistemic layers:

1. **Verified in PDF:** Exact page numbers, section numbers, proposition/lemma labels, formulas, and logical derivations directly observed in `2611.38136v1.pdf` (including layout/coordinate inspection where typography is delicate).
2. **Checked by Sage 10.9:** Algebraic identities, modular/arithmetic congruences, numerical inequalities, and elliptic/CM formulas directly executed in Sage 10.9 (`session: 35bcc1044f7443388b9c0fed5659350b`).
3. **Flagged Suspects / Proof Obligations:** Subtle steps, dense quantifier/order-of-choices dependencies, typographic/notational pressure points, or reliance on specialized external theorems where a formalization or independent line-by-line check must be extra vigilant. (No claim is marked fatal without a verified counterexample.)
4. **Unresolved / Needs Formal Check:** Deep multi-page sub-arguments in the 603-page manuscript not verified line-by-line in full (e.g., `§10–15`, `§20.2–21`, `§33–36`, `§40–43`), plus external literature results cited as black boxes.

---

## Executive Summary of Audit Findings

1. **No Elementary Sign Error or Circularity Found in the Spine:** Across all three primary audit targets—the `-m R` covolume exponent (`Prop 5.1` / `Prop 7.8` / `Prop 7.10` / `Prop 22.1`), the `κ`-dependent auxiliary twist `ξ_κ` inside the product formula (`Prop 23.1` / `§38` / `Prop 44.2–44.3` / `Prop 5.2`), and the Selmer/level-raising/period-ring machinery (`§24–32` / `Appendices A–E`)—Liu's arrangement is **internally coherent** and exhibits a carefully engineered **quantifier/dependency ordering** (`§28.5`, `§32.3`, `§38`, `§45`) that avoids circularity.
2. **All Audited Algebraic Cancellations & Constants Hold in Sage 10.9:** Every algebraic identity, sign check, congruence (`q_0 = 18480`, `d ≡ 9239 mod 18480`, `q_1 | q_2`, `ord_{3 L_0}(4) = L_0`), CM curve/isogeny identity (`§20.1`), three-lines convexity exponent (`§46.2`), and asymptotic scale comparison (`§7.4.1`, `§9.3`, `§16.2`, `§29.1.2`, `§38.4`, `§44.2–44.3.6`, `§45`, `Prop D.1`, `§E.3`) tested in Sage 10.9 passed exactly.
3. **Hardest Formalization Bottlenecks & Subtle Pressure Points:** The true mathematical weight sits in (a) the massive external-literature stack (`[10]`, `[11]`, `[13]`, `[14]`, `[19]`, `[28]`, `[33]`, `[38]`, `[40]`, `[45]`, `[51]`, `[68]`, `[76]`, `[77]`)—especially Harris–Labesse `[33]` (`§9.4`), BLGGT `[11]` at `ℓ = 2` (`§28.2`), and Gan–Qiu–Takeda / Yamana `[28, 76, 77]` (`§17.2`, `§34.2`, `§43.1`); (b) the 48-page integral `p`-adic Hodge theory / `A_inf`–`B_+`–`S_B` period-ring machinery in `Appendices A–E`; (c) the exceptional-prime source Hecke colength estimate (`§21`, `pp. 244–260`); and (d) the deep period-comparison/injectivity/cusp-decay apparatus (`§33–43`). A subtle typographic point (`q_1 = 3 L_0 Q q_0` with baseline `L_0`, NOT `3^{L_0}`) was resolved directly via PDF font-coordinate inspection (`p. 13`, `p. 24`, `p. 598`).

---

## Target 1 (Leap 1): `Prop 5.1`, `Prop 7.8`, `Prop 7.10`, `Prop 16.2`, `Prop 19.1`, `Prop 22.1` (`§4–9`, `§16–22`)

### 1.1 Exact Trace of `-m R` into `Cov(y) ≤ n(A - m R + L)`

**(1) Verified in PDF:**

1. **Definition of `R` (`§5`, `pp. 29–30`):**  
   With `x_1 = ⌊e^W⌋`, `W = x^{ϵ/6}`, `b = min{b' ∈ q_1 x_1 ℤ_{>0} : b' > e^{W^6}}`, `a = x b`, `B = log b`, `u = 3 L_0 Q = |Φ_a|` (`Φ_a = {τ : τ ≡ 1 mod q_0}`), `v = |T|` (`T ⊆ {τ : τ ≡ -1 mod q_0}`), `f = φ(q_0) u`, and `κ_τ = b` for `τ ∈ T` and `κ_τ = x b / x_1` for `τ ∉ T`:
   $$R = a v \bigl(R_{d,q_0}(x) - R_{d,q_0}(x_1)\bigr) + a u R_{d,1}(x_1).$$
   Using `#{τ ∈ Φ_a : ⟨-n⟩ τ ∈ T} = v · 1_{n ≡ 1 mod q_0}` for `1 ≤ n ≤ a` (`p. 29`), summing `S(Y, τ) = ∑_{n ≤ a} Λ(n)(1 - χ_K(n))(Y/n - κ_{⟨-n⟩ τ})_+` over `τ ∈ Φ_a` at `Y = a` yields (`p. 30`):
   $$\sum_{τ ∈ Φ_a} S(a, τ) = R + |Φ_a| s_{av}, \qquad s_{av} = a(\log a - w + c_{d,1}), \quad w = f^{-1} \sum_τ \log κ_τ.$$

2. **Definition of `A` and Prime-Power Regrouping (`§5`, `p. 30`; `§7`, `p. 33`):**  
   With `J(l) = log(l!) + l log(M/Ω)` (`log(M/Ω) = log(M rd(E)/(2π)) + 1 + c_{d,1}`, `p. 30` and `p. 37`), Liu defines:
   $$A = m k \sum_τ \bigl(J(κ_τ) - S(κ_τ, τ)\bigr), \qquad k = r + 1 - m.$$
   Grouping the prime-power sum in `S(Y, τ)` by prime `p` via `S_p(Y, τ) = \frac{1}{2} ∑_{e ≥ 1} (1 - χ_K(p^e))(Y/p^e - κ_{⟨-p^e⟩ τ})_+` and setting `g_p = m(∑_{τ ∈ Φ_a} S_p(a, τ) + k ∑_τ S_p(κ_τ, τ))` (`p. 33`, supported on `F = {nonsplit primes p < x_1} ∪ {N}`, with `g_N = 0` since `N ≥ x_1`) gives:
   $$2 \sum_{p ∈ F} g_p \log p = m \sum_{τ ∈ Φ_a} S(a, τ) + m k \sum_τ S(κ_τ, τ).$$
   Combining with the definitions of `A` and `R` produces the exact algebraic identity (`§7`, `p. 33`; `Lemma 7.4`, `p. 37`):
   $$A - m R + 2 \sum_{p ∈ F} g_p \log p = m k \sum_τ J(κ_τ) + m |Φ_a| s_{av}.$$

3. **Where the Positive `J`-Terms and `-m R` Actually Originate (`§7.4.1–7.4.5`, `pp. 37–53`):**  
   - In `Lemma 7.6` (`(AJ)`, `p. 40`) and `§7.4.3–7.4.4` (`pp. 49–52`), the `σ`-conjugated Schur-jet of the upper lift at arrow scale `c = π_M = \bar{α}` (`|σ(π_M)|^2 = M`) and CM jet scale `|t_σ|^2 = Ω^{-1}` integrates against the Bargmann–Gaussian measure `π^{-D} e^{-||y||^2/2} dy` with singular values satisfying `∑_{τ, i} ρ_{τ, i} = (M/Ω)||Y||^2`.
   - Applying `ρ_i^{λ_i} ≤ λ_i! exp(λ_i (v_M + L_a^{-1}) + ρ_i e^{-v_M - L_a^{-1}})` (`v_M = log(M/Ω)`, `p. 52`) and taking square roots produces `exp(x^{50} + S_j / 2)` for the conjugated operator norm of step `j` (`Lemma 7.7`, `p. 50–52`), where `S_j = ∑_{τ, i} J(λ_{j, τ, i})`.
   - Summing over `0 ≤ j < m` (`Lemma 7.4`, `pp. 37–38`) gives:
     $$\sum_{j=0}^{m-1} S_j ≤ S_{main} + \frac{1}{2} E_0, \qquad S_{main} = m\bigl(|Φ_a| J(a) + k \sum_τ J(κ_τ)\bigr), \qquad E_0 = f a B^3.$$
   - Terminal branching `B_{term}` (`Lemma 7.9`, `pp. 54–57`; `Prop 7.8`, `p. 53`) multiplies by `∏_τ τ(π_N)^{-d_τ}` where `d_τ = a_τ - m h_0` (`a_τ = a · 1_{Φ_a}(τ)`, `h_0 = r^8`) and `π_N \bar{π}_N = N`. At every complex embedding `τ`, `|τ(π_N)|^2 = N`, contributing `N^{-|Φ_a| a + f m h_0}` to the squared norm (`p. 53`).
   - Since `N` is chosen in `Prop 4.1` (`p. 25`) with `log N ≥ m w + (m - 1) G_0 - \frac{15}{2} B` (`G_0 = log(M rd(E)/(2π))`), Stirling's upper bound `log(a!) ≤ a log a - a + 1 + log a` (`p. 37`) cancels BOTH `m a w` and `(m - 1) a G_0` in `m(J(a) - s_{av}) - a log N ≤ a(G_0 + \frac{15}{2} B) + m(1 + log a) ≤ 32 a B`. Multiplying by `|Φ_a| ≤ f` gives `32 f a B ≤ E_0 / 2` (`p. 37`, `p. 53`).
   - Thus `Prop 7.8` (`p. 53`) obtains the squared Weyl norm bound before `c_B`-rescaling:
     $$||\sigma \Theta_1 U_g \phi||^2 ≤ \exp\Bigl(A - m R + 2 \sum_{p ∈ F} g_p \log p + 2 E_0 + x^{99}\Bigr).$$

4. **Cancellation of `2 ∑_{p ∈ F} g_p log p` via `c_B` (`Prop 7.10`, `pp. 57–58`; `Prop 22.1`, `pp. 264–265`):**  
   - Setting `P_g = c_B U_g` with `c_B = ∏_{p ∈ F} p^{-⌊g_p - e_p⌋} ∈ ℚ_{>0}`:
     - At every `p ∈ F`, `v_p(c_B) = -⌊g_p - e_p⌋`, so the cleared local gauge exponent is `e_p - g_p - v_p(c_B) = e_p - g_p + ⌊g_p - e_p⌋ ≤ 0` **unconditionally** (whether `g_p - e_p ≥ 0` or `g_p - e_p < 0`; in particular at `p = N`, `g_N = 0` and `e_N = 2 m f b`, so `⌊g_N - e_N⌋ = -2 m f b`, clearing the `N^{2 m f b}` factor of `§19.4.2`, `p. 224`).
     - At infinity, using `-⌊t⌋ ≤ -t + 1` unconditionally:
       $$\log c_B = -\sum_{p ∈ F} ⌊g_p - e_p⌋ \log p ≤ -\sum_{p ∈ F} g_p \log p + \sum_{p ∈ F} e_p \log p + \sum_{p ∈ F} \log p ≤ -\sum_{p ∈ F} g_p \log p + E_0 + b$$
       (using `Lemma 7.1`: `∑ e_p log p ≤ E_0`, and `∑_{p ∈ F} log p ≤ x_1^2 + log N ≤ b`, `p. 58`).
     - Multiplying `||σ Θ_1 U_g φ||^2` by `c_B^2` cancels `2 ∑_{p ∈ F} g_p log p` and yields `||σ Θ_1 P_g φ||^2 ≤ exp(A - m R + 4 E_0 + 2 b + x^{99}) ≤ exp(A - m R + L)` (`L = f a B^4`, `p. 58`, `p. 265`).

### 1.2 Sign Checks (`R < 0` vs `R > 0`), `(n - D)(A + L) ≤ 0`, `§9.2–9.3`, and `§16.2`

**(1) Verified in PDF:**
- **Sign of `R` in `Cov(y) ≤ n(A - m R + L)` and `Prop 5.3` (`pp. 30–31`):**
  - `A ≥ 0` for large `x`: `S(κ_τ, τ) ≤ 2 κ_τ ∑_{n ≤ a} Λ(n)/n ≤ 5 κ_τ B` while `log(M/Ω) ≥ 19 B` (`p. 30`), so every summand of `A` is nonnegative. Also `L = f a B^4 > 0`.
  - Hadamard's inequality on `y = (y_1, ..., y_n)` with `||σ Θ_1 y_i||^2 ≤ e^{A - m R + L}` gives `det Gram(σ Θ_1 y) ≤ e^{n(A - m R + L)}` for **all** `R ∈ ℝ`:
    - If `R < 0`, `A - m R + L` is larger (a weaker upper bound on `Cov(y)`), and `n m R < 0 ≤ D(4 L + 2 I_0)` holds trivially in `Prop 5.3`.
    - If `R > 0` (even if `A - m R + L < 0`, so `e^{n(A - m R + L)} < 1`), `Cov(y) ≤ n(A - m R + L)` remains a valid bound on `log det Gram(σ Θ_1 y)`, and `Prop 5.2` (`D(A - 3 L) ≤ c + 2 δ`) rearranges to:
      $$n m R ≤ (n - D)(A + L) + D(4 L + 2 I_0).$$
    - Because `n ≤ D` and `A + L ≥ 0`, `(n - D)(A + L) ≤ 0` holds **regardless of the sign of `R`**, giving `n m R ≤ D(4 L + 2 I_0)` (`p. 31`).
    - With `n ≥ (1 - 4/b^2) D ≥ D/2` (`b ≥ 3`), `I_0 = 10 f a B^3 log(1 + 2 b^2) ≤ 30 L` (`B ≥ 128`), this gives `m R ≤ 8 L + 4 I_0 ≤ 128 L ≤ f a B^5` (`Prop 5.3`, `p. 31`).
- **Moment bounds and translated span (`§9.2–9.4`, `§16.2`, `§45`, `pp. 67–73`, `181–183`, `545`):**
  - `Prop 9.2` (`p. 67–68`): `||p B P_U||^2_{HS} ≥ dim U - 5 b^{-4} d_X` (from `||B^* B - I||^2_{HS} ≤ b^{-12} d_X` and `||(1 - p) B||^2_{HS} ≤ 4 b^{-4} d_X`).
  - `Prop 9.3` (`p. 68–69`): `(D/|G|) ∑_{s ∈ G} ||B_s||^2_{HS} ≤ (1 + 9 b^{-4}) d_X^2` (using `Prop 9.4`, `D ≤ |G| B mass(E, r)`).
  - `Lemma 16.1` & `Prop 16.2` (`pp. 182–183`): with `η_1 = (8 b^2)^{-1}`, `|t| d_X ≤ \frac{5}{2}(1 + log(b^2/2)) D ≤ 5 D log(1 + 2 b^2)`, and `dim(X/S) ≤ b^{-8} d_X` (`Prop 6.2`, `p. 32`) gives `dim ∑_{g ∈ t} P_g(S) ≥ (1 - 2/b^2 - 2/b^2) D = (1 - 4/b^2) D`.
  - In `§45` (`p. 545`), `||p (v_G ν)^{-1/2} Π C^{-1} P_{C(S)}||^2_{HS} ≥ (1 - 5 b^{-4} - b^{-8}) d_X > 0` follows immediately from `Prop 9.2` with `U = C(S)` and `dim C(X) - dim C(S) ≤ b^{-8} d_X`.

**(2) Checked by Sage 10.9 (`session: 35bcc1044f7443388b9c0fed5659350b`):**
- `log(a!) ≤ a log a - a + 1 + log a` verified for all integers `1 ≤ a < 200`.
- Exact cancellation in `m(J(a)_{upper} - s_{av}) - a(m w + (m - 1) G_0 - (15/2) B) = (15/2) B a + G_0 a + m log a + m`.
- Exact algebraic identity `n m R - ((n - D)(A + L) + D(4 L + 2 I_0)) + (n(A - m R + L) + 2 D I_0 - D(A - 3 L)) = 0`.
- `Lemma 16.1` contraction rate `13/32 ≥ 2/5` (`diff = 1/160`).
- `Prop 16.2` inequalities `(5/2)(1 + log(b^2/2)) ≤ 5 log(1 + 2 b^2)` and `5 b^{-8} log(1 + 2 b^2) ≤ 2/b^2` verified for `b ∈ {3, 5, 10, 128}`.
- `Prop 9.3` exponent bound `11 j + (11/2) r ≤ 6(r + 1 - m)` verified (since `11 j + 6 m ≤ (23/2) m ≤ 12 m ≤ r/2`).

---

## Target 2 (Leap 2): `Prop 23.1` & `Prop 5.2` with `κ`-Dependent `ξ_κ` (`§23`, `§38`, `§42–45`)

### 2.1 How `ξ_κ` Depending on `κ = (ℓ, ι)` Works Globally in the Product Formula

**(1) Verified in PDF:**

This is the most subtle structural point of the entire proof, and our inspection of `§23` (`pp. 266–268`), `§38` (`pp. 446–458`), `§42.1` (`pp. 499–504`), `§44.1–44.3` (`pp. 529–543`), and `§45` (`pp. 545–546`) shows **how Liu keeps it consistent without leaking `κ`-dependence into `Cov(y)`, `Ind(y)`, or `G_1`**:

1. **What Is Fixed Before Any `κ` Is Chosen:**
   - The target space `V`, the independent tuple `y = (y_1, ..., y_n)` (`Prop 22.1`), the completion vectors `z_1, ..., z_s ∈ Z` (`Prop 44.3`, `p. 543`: note `Z = {|G| p s_0 r_0 η : η ∈ S_H}` is defined over a number field *before* any twist `ξ` or coefficient place `κ` is chosen, using `s_0 = H^∨ N_{path}/β_0` from `§44.3.4`), and hence the full basis `w = (y, z)` of `V` (`p. 545`).
   - Therefore `G_1 = det Gram(Θ_1 w)` is a **single fixed complex number**, independent of `κ` and `ξ_κ`, and `Cov(y) ≤ c` and `b_{short} = 2 x_1^2 b^2` depend ONLY on the untwisted lift `Θ_1`.
   - At each `ℓ`, the clearing matrix `U_κ` for `y` (`Prop 22.1`, `pp. 264–265`) is constructed from the fixed submodule `(Y_Λ^m M_ι + p^{j_p} M_ι) ∩ S` (or `U_0^{m/2}`-preimage at `N`), which works **jointly for every allowed twist `ξ` of modulus prime to `ℓ`**, with determinant bound `v_κ(det U_κ) ≤ a_ℓ` **independent of the embedding `ι` above `ℓ`** (`Ind(y) ≤ δ`).

2. **Why `G_{ξ_κ}` Handles `κ` and `\bar{κ}` on the Same Twist `ξ = ξ_κ`:**
   - At each `κ = (ℓ, ι)` (`\bar{κ} = (ℓ, ι ∘ conj)`), Liu selects ONE auxiliary twist `ξ = ξ_κ` of exact support `Q(ξ_κ)` **prime to `ℓ M N`** (`§38.3`, `p. 452`).
   - Because `\bar{κ}` lies over the **same rational prime `ℓ`**, `Q(ξ_κ)` is prime to `ℓ` for `\bar{κ}` as well. Thus:
     - `U_{\bar{κ}}` (from `Ind(y)`) clears `Θ_{ξ_κ} y` at `\bar{κ}`, and `U_κ` clears `Θ_{ξ_κ} y` at `κ` (`p. 267`).
     - `Prop 44.3` (`p. 543`) constructs ONE scalar `γ_{ξ_κ} = c_{ξ_κ} / c_1 ≠ 0` such that `γ_{ξ_κ} Θ_{ξ_κ} z` is integral at **every** coefficient embedding above `ℓ` (`§44.3.4`, `p. 541`), hence at **both `κ` and `\bar{κ}`**!
   - In the Hermitian Gram matrix (`conjugate-linear` in the first slot), applying `ι` (`κ`) to `⟨v_-, v_+⟩_J` maps the first slot via `ι ∘ conj = \bar{κ}` and the second slot via `κ` (`p. 267`, lines 362–375). Applying `diag(U_{\bar{κ}}, γ_{ξ_κ} I_s)` to the first slot and `diag(U_κ, γ_{ξ_κ} I_s)` to the second slot of **the same `Θ_{ξ_κ} w`** yields an `ℓ`-integral matrix at `κ`, giving (`p. 267`):
     $$|\det U_{\bar{κ}}|_{\bar{κ}} \, |(\gamma_{ξ_κ} \bar{γ}_{ξ_κ})^s G_{ξ_κ}|_κ \, |\det U_κ|_κ ≤ 1.$$
     Since `|det U_κ|_κ ≥ ℓ^{-a_ℓ}` and `|det U_{\bar{κ}}|_{\bar{κ}} ≥ ℓ^{-a_ℓ}` with `a_ℓ` independent of the embedding above `ℓ`, the family `((γ_{ξ_κ} \bar{γ}_{ξ_κ})^s G_{ξ_κ})_κ` has height `≤ 2 δ` with multiplier `H = 1`!

3. **How `G_1 = ((γ \bar{γ})^s G_{ξ_κ}) · (γ \bar{γ})^{-s} · (Z_1 / Z_{ξ_κ})` Preserves a Single `κ`-Independent Multiplier:**
   - Recall the definition of `Height((f_κ)_κ) ≤ j` (`§23`, `p. 266`): there must exist a **SINGLE** `H ≠ 0` (independent of `κ`) and bounds `α ∈ ℝ`, `e_ℓ ≥ 0` (independent of `ι` above `ℓ`) with `|σ H| ≤ e^α` (`∀ σ ∈ Aut(ℂ)`), `|H f_κ|_κ ≤ ℓ^{e_ℓ}` (`∀ κ`), and `α + ∑_{ℓ ∈ U} e_ℓ log ℓ ≤ j`.
   - For `(γ_{ξ_κ} \bar{γ}_{ξ_κ})^{-1}`, `γ_{ξ_κ} \bar{γ}_{ξ_κ} ∈ ℚ ∩ ℝ_{>0}` (`§44.3.6`, `p. 543`), and `Prop 44.3` uses multiplier `1` and uniform bound `2 m^2 t e_ℓ` (`≤ b`).
   - For `Z_1 / Z_{ξ_κ}`, `Prop 44.1` (`eq. (102)`, `p. 534`) factors:
     $$\frac{Z_1}{Z_ξ} = \left(q_ξ^{-m r t} \prod_{1 ≤ i < j ≤ m} Q_{ij}(ξ)\right)^{-D} \prod_{j=1}^m \frac{Z_j(1)}{Z_j(ξ)},$$
     using `G_ξ = Z_ξ det Gram(w)` (`p. 266`), the Rallis operator trace identity `tr_V(h) = tr_{V_j}(h)` (`§9.4 (4)`, `p. 73`; `§44.1`, `p. 533`), and `(GC1)–(GC2)` (`p. 530`).
   - In `Prop 44.2` (`eq. (103)`, `pp. 534–535`), the **single `κ`-independent multiplier** is:
     $$H_{chain} = \prod_{j=1}^m ∆_j(1) h_j^D \neq 0,$$
     where `∆_j(1) = det(Π_1 U_1|_{im u_{j,1}})` depends ONLY on the untwisted lift (`§42.1`), and `h_j = ∏_p (H_p c_{0,p} \bar{c}_{0,p})^2` (`§38.5–38.6`, `pp. 456–458`) uses ONLY the fixed untwisted reference multiplier `H_p = I_{ref}/||u_1||^2` (`(RT6)`) and the fixed numerator constant `c_{0,p} = t_0 L_{twist} L_{geom}` (`Prop 37.2`, `p. 443`), both completely independent of `κ` and `ξ_κ`!
   - Why does `H_{chain} (Z_1 / Z_{ξ_κ})` still satisfy the `κ`-valuation bound when `ξ_κ` varies with `κ`? Because in `(RT4)–(RT5)` (`p. 456`) and `§42.1.4` (`pp. 503–504`), for a fixed `κ` and its chosen `ξ_κ`:
     - `Prop 37.2` is applied at `κ` and at `\bar{κ}` to **that same `η = ξ_κ^j`** (`p. 444`, `p. 456`), producing two tests `a, a'` both integral at every embedding over `ℓ` and orthogonal to all false lifts;
     - `(RT2)` (`§38.4`) and `Λ = D_Z` (`§42.1.4`) are applied at `κ` to **that same `ξ_κ`**, giving `v_κ`-bounds in terms of `B_ℓ = C_ℓ + v_ℓ(h_1)` and `e_ℓ`, which depend ONLY on `ℓ` (`(RT3)`, `p. 455`)!
   - Combining `|σ H_{chain}| ≤ e^α` with `|σ G_1| ≤ e^{c + s b_{short}}` bounds the entire `Aut(ℂ)`-orbit of `H_{chain} G_1`, forcing `H_{chain} G_1` to be algebraic (`§23`, `p. 266`); applying the product formula over `K = ℚ(H_{chain} G_1)` (`∑_{w | ℓ} [K_w : ℚ_ℓ] = [K : ℚ]`) yields `0 ≤ c + 2 δ + s(b_{short} + j_γ) + j_Z` (`Prop 23.1`, `p. 267`), and `§45` (`pp. 545–546`) yields `D(A - 3 L) ≤ c + 2 δ` (`Prop 5.2`).

**(2) Checked by Sage 10.9 (`session: 35bcc1044f7443388b9c0fed5659350b`):**
- Exact match of all 4 error-ratio terms in `Prop 44.2` (`p. 535`, lines 398–402) when divided by `L/m`: `3 m^2/(x B^2) + r/(k B) + 10 m^2 x_1/(f x b B^4) + 6/B`.
- Exact match of the `-A = -m k d_{dir}` cancellation (`p. 535`): `m` lifts `× 2` (from squaring in `H_j(η)/H_j(1)`) `× (k/2)` main pairs `= m k` copies of `-d_{dir}`.
- Exact match of the `q_{ξ}` exponent `m^2 t^2 + m^2 t + m r - m^2` in `γ_ξ \bar{γ}_ξ` (`§44.3.6`, `p. 543`).
- Exact check of `§45` (`p. 546`): `s(2 x_1^2 b^2 + b) ≤ D b` from `s ≤ 4 D / b^2`, `x_1^6 ≤ b`, `b ≥ 128`.
- Exact check of `§29.1.2` / `§38.4` (`pp. 313, 455`): `4 · 27 · 10^6 = 108 · 10^6` and `(108 · 10^6 (f m / k) b B) / J_* = 108 · 10^6 m^2 / (x B^2)`.

**(3) Flagged Suspects / Proof Obligations in Leap 2:**
- **Overline Rendering / Typo Check in `§23` (`p. 266`) and `§20.1` (`p. 226`):** Plain-text extraction prints `ι : ℂ ≃ ℚ_ℓ` (`p. 266`, line 292) and `ι_p : ℂ → ℚ_p ↪ ℂ_p` (`p. 226`), whereas mathematically `ι` must map `ℂ` to `\overline{ℚ}_ℓ` (the algebraic closure of `ℚ_ℓ`, matching "extending a bijection of transcendence bases to the algebraic closures" on `p. 266`). Any formalizer should treat `ι : ℂ ≃ \overline{ℚ}_ℓ` (`\overline{ℚ}_ℓ` of cardinality continuum) as the intended domain/codomain.
- **Minor Label Slip in `§38.6` (`p. 457–458`) and `§44.2` (`p. 535`):** The table on `p. 457` puts the `7(m/2) + k/2` pairs (hence `7m/2 < u ≤ (7m + k)/2`) in **Row 1** (`µ_j^0 υ_1^{j + (t - 11m - 1)/2}`, sign `+`), whereas the prose on `p. 458` (line 772) and `p. 535` (line 405) calls them "in the **third** measured exchange of Section 39.4" (because in `§39.4`, `p. 466–467`, the three exchanges occur sequentially and the third exchange `c a_j` carries `z_* = 7e + k/2`!). Mathematically this is consistent (`§39.4.1`, `p. 467`, line 125–132 confirms `ν_* = µ_j^0 υ_1^{n_j}` is the third exchange factor), though the prose/table ordering could confuse a reader.
- **Subtle Positivity / Nonvanishing Chain for `Prop 44.2` (`Z_j(1) > 0`, `Z_ξ > 0`, `∆_j(1) ≠ 0`, `c_{meas} ≠ 0`, `c'_ϑ ≠ 0`):** Every single one of these nonvanishing claims is explicitly addressed in the text, **provided** `§41.1.6` (`P` injective, `p. 491`), `§42.5` (`p. 510–512`), `Prop 39.1` (`c'_ϑ G^*_ϑ u_{j,ϑ} = P`, `p. 471`), `§34.1.2` (Gaussian Bargmann positivity, `p. 378`), and `§44.1` (`(GC1)–(GC2)`, `p. 530`) hold cleanly. None of them is left unargued, though `§40–43` is one of the densest analytic/harmonic-analysis blocks in the paper.

---

## Target 3 (Leap 3): Selmer Bounds, Trace Congruences & Period Rings (`§24–38`, `Appendices A–E`)

### 3.1 Dependency DAG and Circularity Audit

**(1) Verified in PDF:**  
Tracing `§4–6`, `§16`, `§22`, `§24–32`, `§37–38`, `§42.1`, `§43–45` establishes the following **strictly acyclic** dependency order at fixed `(d, ϵ)` and large integer `x`:

1. **Original Automorphic Datum (`§4–16`, `§22`):** Fix `q_0 = 18480`, `d ≡ 9239 mod q_0`, scales `m, r, k, s, Q, L_0, q_1, q_2, W, x_1, b, a, B`, level primes `p_0, p_1, N`, source `S ⊂ X` (`dim X ≤ 2 dim S`, `d_X > 0`), `V ⊂ W` (`D = dim_ℂ V > 0` by `Prop 16.2` + `Prop 9.4`), translates `t`, basis `y = (P_{g_i} φ_i)_{i=1}^n`, and `c_{meas} ≠ 0` (`§45`, `p. 545`, from `Prop 9.2`, `Prop 19.1`, `Lemma 17.2`, and `P` injective).
2. **Coefficient Place & Original Main Summands (`§28.2–28.4`, `§38.2–38.3`):** Fix `κ = (ℓ, ι)`. Form the finite sets `A` (rank `r` good systems on `W_m`) and `B` (rank `1` main critical pairs), and `P_{ram}` (`§38.2–38.3`). Fix the inertial reference `g_0` at one old split place `w_* ∈ S_M` away from `ℓ`, the Selmer cutoff `M = (4f+3)r u_ℓ + 2` (`§28.4`, `p. 304`), and the norm cutoffs `M'_j > β_j^{norm} + 1` (`Prop 28.2`, `p. 305`).
3. **Uniform Local Crystalline Colength (`§29.1`, `Appendices A–E`):** At `v | ℓ`, the local class `Q_v` of potentially crystalline lattices depends ONLY on the original upper jump support and old inertial types (`p. 308–309`). `Lemma 29.1`, `Prop C.1` (`p. 575`), `Prop D.1` (`p. 589`), and `Prop E.1` (`p. 599`) bound `c_{crys}(L, ν) ≤ ∑_{v | ℓ} ∆_v(L)` **uniformly in the depth `ν`**, BEFORE `ξ_κ` or `ν` or the raised primes are chosen.
4. **Auxiliary Twist `ξ_κ` Selection (`§24–28.5`, `§38.3`):** `Prop 28.2` (`pp. 304–306`) uses `Lemma 26.1` to fix torsion bound `ℓ^H` *before* choosing `N_{tor} ≥ H` and the finite auxiliary prime set `Q = J` (chosen **prime to `ℓ p_0 p_1 N`** in `§38.3`, `p. 452`). Then one torsion tuple `(ζ_w)_{w ∈ Q}` produces `ξ_κ` (whose powers `ξ_κ^1, ..., ξ_κ^m` all have exact support `Q`, prime to `ℓ M N`), jointly bounding `sel ≤ (4f+3)r u_ℓ + 2^{-ℓ} = e_ℓ`, `ram ≤ 2^{-ℓ-1}`, and all signed critical ratios `R_{p, ϵ}(ξ_κ^j)` (`(RT1)`).
5. **Trace Congruence Depth `ν` & Level Raising (`§29.2–29.5`, `§30.3–32.3`, `§38.4`):** With `ξ_κ` now fixed, `§32.3` (`p. 351`) takes the finitely many original-level systems in the fixed type space, computes `n_0 = ∏_k λ_k`, `n_1 = C_G^2 n_0`, `n_2 = 2 n! n_1^{|I|+1}`, and chooses `ν ≥ v_ℓ(n_2)`. Only *after* `ν` is fixed does `§29.4` select the level-raising primes `J_{raise}` (explicitly **disjoint from `Q(ξ_κ) ∪ \overline{Q(ξ_κ)}` and `ℓ M N`**, `p. 343`, line 232). Because `J_{raise}` is prime to `ℓ`, the raised systems retain the exact same local class `Q_v` at `v | ℓ` (`p. 341`), and because `Prop 28.2` bounded the *divisible-coefficient* Selmer module `S_0` (`§25.2`), the bound `sel` transfers unchanged to the enlarged DVR `O` (`§38.2`, `p. 451`) and holds at depth `ν` (`§31.3.1`, `p. 343`).
6. **Clearing & Completion (`§38.4–38.6`, `§42.1`, `§43–45`):** `Prop 32.1` yields the good-image clearing operator `D_Z` with determinant allowance `r' C_ℓ`, giving `(RT2)` and `log |∆_j(ξ_κ)|_κ ≤ D r β_{j, ℓ}` (`§42.1.4`), which feed `Prop 44.2–44.3` and `Prop 23.1` (`Prop 5.2`).

**Verdict on Circularity:** No circularity detected between `ξ_κ`, conductor/level raising `J_{raise}`, `ν`, `Q_v`, or `c_{ss}, c_{meas}, D`.

### 3.2 Audit of Selmer Bounds (`§24–28.5`), Trace Congruences (`§29–32`), and `Appendices A–E`

**(1) Verified in PDF:**
- **`Lemma 24.1` (`pp. 268–270`):** Cleanly handles the tame Frobenius/inertia relation `A_{ϕ_j} A_{γ_j} = A_{γ_j} A_{ϕ_j}` (via `[16, Lemma 5.1]`), wild inertia triviality (`q_j ≡ 1 mod ℓ^N`), and the uniform `N` threshold `N - sup_{j ≥ 1} {log_ℓ j - (j - 1) a_0}` for `∑_{a=0}^{ℓ^N-1} (1 + z)^a`.
- **`Lemma 25.1` & `§25.1–25.2` (`pp. 280–282`):** Uses Hermite finiteness `[46, Thm 8.42]` on `H = ker(all χ_w) ∩ ker(ρ mod ℓ^M)` to factor all `C(x)` cocycles through a single finite quotient `G_E / H_1`, turning `λ(C(x))` into `min_j v(P_j(x))` over maximal minors of `A_+(X)`. Transfer to divisible coefficients (`§25.2`) cleanly requires `v(P(x')) < M`.
- **`Lemma 26.1` (`pp. 282–284`):** Joint torsion specialization across `m` powers `(ζ_w^j - 1)_w` via Gauss valuations `v_t(g)` and harmonic sum `B + 1 < δ ∑_{h = H_1}^H 1/(h+1)`.
- **`Appendices A–E` (`pp. 551–599`):**
  - `Appendix A` (`pp. 551–558`): Constructs `S = W(k)[[z]] ⊂ A_{inf}`, `A_{max} = A_{inf}[E/p]^∧_p`, `B_+ = A_{max}[1/p]`, and the chart bicommutant `S_B` (closure of `S[1/p]` in `B_+`), proving `S`-freeness of the solution module (`§A.1`), tilt approximation via Ax–Sen–Tate `[6]` (`§A.2`), uniform `p^{h+1}` denominator clearing (`§A.3`), construction of `U = (E τ)^a M, W' = (E τ)^b M^{-1}` over `B_+` (`§A.4`), retraction filtration preservation (`§A.5`), and covector divisibility `(1)` (`§A.6`).
  - `Appendix B` (`pp. 558–566`): Proves `det Q ≢ 0 mod p` (`Lemma B.1`, `pp. 558–559`), constructs `n_i = τ^{-b} Q_i` (`QQ' = τ^{2b} I`, `YZ = E^{2b} I`), and controls divided Galois differences `(gx - x)/(z τ)` (`§B.2.1`) and standard orders `φ^l M_T` (`§B.3`).
  - `Appendix C` (`pp. 567–575`): Computes the tame cup-product annihilator `p^{3 k_0 + 150(η + W_* + 1)}` (`Prop C.1`) at `ℓ = p_0, p_1` (`p > β + n_0 + k_0 + 2`) via Artin–Schreier–Witt (`φ - 1` on `W_m(m_{C_p^♭})`) and corestriction (`(p, [G_{ℚ_p} : H]) = 1`).
  - `Appendix D` (`pp. 575–589`): Extends divided depth operators `C(a, n) = v_p(n) + D_E + 3a` (`p = 2` included via `v_2(θ ∆_z) = 1 + 1/e > 1`, `§D.1`), controls `J_r(j; R)` ideals (`§D.2`), proves convergence radius `p^{4 δ}` of `φ^l(Z)` (`§D.3`), and terminates in two regimes (`sparse` for `ℓ ≤ Q_*` and `two-start` for `ℓ > Q_*`, `Prop D.1`).
  - `Appendix E` (`pp. 589–599`): Bounds off-level colength `∆_v(L) / v_{ord}(ℓ) ≤ 10^5 d_v(ρ K_ℓ m + µ λ_ℓ)` (`Prop E.1`), with exact vanishing (`∆_v(L) = 0`) when `ℓ > Q_*` and `λ_ℓ < ⌊h/5⌋`.

**(2) Checked by Sage 10.9 (`session: 35bcc1044f7443388b9c0fed5659350b`):**
- **Resolution of `q_1 = 3 L_0 Q q_0` (`p. 13`, `p. 24`, `p. 28`, `p. 598`):** PDF `visitor_text` y-coordinate/font-size inspection proved `3 L_0` has `L_0` on the baseline (`fs=10.91`), i.e. `3 · L_0`, NOT `3^{L_0}`. With `L_0 = 3^{u_3 + 4}` (`u_3 = ⌊log_3 s⌋`), `3 L_0 = 3^{u_3 + 5}`, matching `q_1 = 3^{u_3 + 5} 2^s q_0` on `p. 598`. Sage verified:
  - `v_3(q_1) = u_3 + 6 ≤ s + 6 = v_3(q_2)` for all `1 ≤ s < 500`, confirming `q_1 | q_2` (`§4.4`, `p. 28`).
  - `ord_{3 L_0}(4) = L_0` verified for `u_3 = 0..4` (`p. 24`).
  - At `ℓ = 2, 3, 5`, `e_v^{ram} = φ(ℓ^{v_ℓ(q_1)})` and `D_E = 1 + v_ℓ(e_v^{ram})` equal `(2^{s+3}, s+4)`, `(2·3^{u_3+5}, u_3+6)`, `(4, 1)` (`p. 598`).
- **Frame Primality & `9239 mod 18480` (`§4`, `§29.1.1`, `p. 310`):**
  - `18480 = 2^4 · 3 · 5 · 7 · 11`. For `d ≡ 9239 (mod 18480)`: `-d ≡ 1 (mod 8)` and `kronecker(-9239, p) = +1` for `p ∈ {3, 5, 7, 11}` (all primes dividing `q_0` split in `K`).
  - `9239^2 ≡ 1 (mod 18480)` and `9239 ≢ ±1 (mod 18480)`, confirming `p. 310`: no power of `d` can be `-1 mod q_0`, forcing common CM sign across all thick embeddings at `ℓ = d`.
- **`Prop D.1` Constants (`pp. 587–589`):** `51(12 M + 1) ≤ 1000 M` (`M ≥ 1`) and `51(120 K + 24 L + 1) ≤ 10000(K + L)` (`K ≥ 1, L ≥ 0`) both verified exact.
- **`§20.1` CM Elliptic Identities (`p. 226`):** `sum s(u_i) = -48`, `prod s(u_i) = -4096 = -2^{12}`, `j = 6912(3 e^2 - 1)^3/(9 e^2 - 4)`, and the 2-isogeny `(X + a + b/X, Y(1 - b/X^2))` all verified symbolically to `0`.
- **`Prop 46.2` Three-Lines Exponent (`p. 548`):** `2 κ(1 - λ) - λ = -\frac{1}{12}(2 β - 1)(β + 2) ≤ -\frac{5}{12}(β - \frac{1}{2})` at `σ = β` verified symbolically.

**(3) Flagged Suspects / Proof Obligations in Leap 3 & Appendices:**
- **Baseline vs. Superscript Typography (`p. 13`, `p. 24`, `p. 598`):** Plain-text PDF extractors render `3 L_0` as `3L 0` (which looks visually similar to `3^{L_0}` when `L_0` has a subscript). Also on `p. 312`, `§29.1.2` alternates between `h_2 = r^8` and `h` (`= r^8` from `p. 309`). Formalizers reading extracted text must preserve `3 · L_0`.
- **External `p`-adic Hodge & Automorphic Citations (`§28.2`, `§28.4`, `§29.1`, `§D.2`):** The paper invokes BLGGT `[11, Thm 2.1.1]` and `[10, Thm 1.1, 3.1]` (including at `ℓ = 2`), Caraiani `[19, Thm 1.2]`, Labesse `[40, Cor 5.3]`, Harris–Labesse `[33]`, Bloch–Kato `[15, Cor 3.8.4]`, Tate `[72]`, Berger `[12]`, Bhatt–Morrow–Scholze `[13]`, Bhatt–Scholze `[14]`, and Kisin `[39]`. Checking every subtle hypothesis (especially parity/polarization at `ℓ = 2` in `[11]` and `[13, 14]`, and the exact sign/measure normalization in `[33]` and `[28, 76, 77]`) is a major formalization obligation.

---

## Layer 4: Unresolved / Needs Formal Check (Outside Line-by-Line Verification Scope)

The following deep technical sub-arguments in the 603-page paper were structurally mapped and spot-checked, but were **not** audited line-by-line in full and remain open formalization/verification obligations:

1. **Part II Full Orbital Integral & Fourier Bounds (`§10–15`, `pp. 74–180`):** Specifically the truncated-to-full orbital error `(36)`, equal-link open estimate `(34)`, moment comparison `(33)` (`b^{11 k f} D_{id} ≤ D_{main} ≤ (M/b^6)^{k f} D_{id}`), real Bessel asymptotics (`§12.7–12.10`), and Schur's test (`§15.6–15.8`).
2. **Part III Exceptional-Prime Hecke Colength (`§20.2–21`, `pp. 233–260`):** Specifically the depth count, rank-two defect estimate (`§21.2`), joint invariant average `I_j` (`§21.6`), and Smith normal form colength bound `Prop 21.1` (`p. 260`).
3. **Part V Period Comparison, Injectivity & Cusp Decay (`§33–37`, `§39–43`, `pp. 355–446`, `458–529`):** Specifically the marked period vanishing (`§33.1`), Fock/bargmann Gaussian positivity (`§34.1.2`), normalized period exchange (`§36`), four-block numerator construction (`§37.2`), three-exchange gluing adjoint `Prop 39.1` (`p. 471`), injectivity at maxima (`§41.1.6`, `p. 491`), quantitative cusp reduction & smoothing removal (`§42.2–42.5`), and deeper-level theta transport `Prop 43.1` (`p. 529`).
4. **Formalization Gap vs. Lean 4 Assembly:** Relative to `ReducedLiuCoreHoles` in the Lean assembly, Parts II–V + `Appendices A–E` constitute the full automorphic/Galois/period-ring core (`~520` pages of the manuscript), while Part VI (`§46–47`) provides the analytic Mellin/zero-free-box closure.

---

## Summary Table: Top Strengths vs. Hardest Bottlenecks

| Category | Item | Exact PDF Location | Epistemic Status |
|---|---|---|---|
| **Top Strength 1** | Exact `-m R` cancellation via Bargmann jet + `N^{-|Φ_a| a}` + `c_B` | `§5` (`pp. 29–31`), `§7.4.1–7.4.5` (`pp. 37–53`), `Prop 7.10` (`pp. 57–58`) | Verified in PDF & Checked by Sage 10.9 |
| **Top Strength 2** | `κ`-dependent `ξ_κ` isolated via untwisted `G_1`, `H_{chain}`, all-twist `U_κ, U_{\bar{κ}}`, and `γ_{ξ_κ}` at `{κ, \bar{κ}}` | `Prop 22.1` (`p. 264`), `Prop 23.1` (`pp. 266–268`), `§38.5–38.6`, `Prop 44.2–44.3` | Verified in PDF & Checked by Sage 10.9 |
| **Top Strength 3** | Acyclic quantifier DAG (`ξ_κ` before `ν` before `J_{raise}` disjoint from `Q(ξ_κ)`) & `q_0 = 18480, d ≡ 9239` arithmetic | `§4` (`p. 24`), `Prop 28.2` (`p. 304`), `§29.1.1` (`p. 310`), `§32.3` (`p. 351`), `§38.3` (`p. 452`) | Verified in PDF & Checked by Sage 10.9 |
| **Bottleneck 1** | External automorphic/Galois black boxes (`[10, 11, 19, 28, 33, 40, 51, 68, 76, 77]`) | `§9.4` (`pp. 70–73`), `§17.2` (`pp. 188–190`), `§28.2` (`pp. 294–296`) | Unresolved / Needs Formal Check |
| **Bottleneck 2** | Integral `p`-adic Hodge period rings (`A_{inf}, A_{max}, B_+, S_B`) & two-regime depth lifts | `§29.1` (`pp. 306–313`), `Appendices A–E` (`pp. 551–599`) | Verified structurally; full formalization open |
| **Bottleneck 3** | Period-exchange injectivity, cusp reduction & deeper-level transport (`P` injective, `c'_ϑ ≠ 0`, `c_{meas} ≠ 0`) | `§33–36`, `§39–43` (`pp. 355–446`, `458–529`) | Flagged Proof Obligation / Needs Formal Check |
| **Bottleneck 4** | Orbital integral truncation, Schur test & exceptional-prime Hecke colength | `§10–15` (`pp. 74–180`), `§20.2–21` (`pp. 233–260`) | Unresolved / Needs Formal Check |
| **Minor Typo Note** | `3 L_0` vs `3^{L_0}` plain-text ambiguity; `h` vs `h_2` (`p. 312`); `ℂ ≃ ℚ_ℓ` overline (`p. 266`); Row 1 vs "third exchange" (`p. 457–458`) | `pp. 13, 24, 226, 266, 312, 457–458, 535` | Verified in PDF (`visitor_text` & Sage 10.9) |
