# RH Liu Finite-Level Doubling Seesaw & First-Arrow Closure (`v0.1`, 2026-12-03)

**Release Directory:** `RH_LIU_FINITE_DOUBLING_SEESAW_v0_1_20261203/`  
**Authorization & Attribution:** Authorized by `saphir`; `fvlt-fourier v0.11.0` (`Prop5_2TupleInspector`) authored by Astra; `LIU_TIER_A_20261203` (`25` modules, `35` declarations) authored by Sol (`discipline`); finite Weil doubling models (`U(1)` mod `5` and non-abelian `GL_2(F_2)`), Lean `4.35.0` formalization (`LiuDoublingSeesawFinite.lean`), and `27`-module (`45`-declaration) kernel replay verification executed by Vision (`vision`).  
**Epistemic Standing:** Zero `RH`/`GRH` assumptions, zero `sorry`, `-DwarningAsError=true`, zero Wolfram calls. Every matrix in `evidence/doubling_inspector_results.json` is constructed directly from first principles of the finite Weil representation (never by inverting $A^* G A$), and `LiuDoublingSeesawFinite.lean` formally proves the arbitrary-rank finite-group doubling seesaw, point-support comparison reduction (`V = id`), $\ell^1$ off-diagonal perturbation bound, and unconditional injectivity of `(V, A, B)`. Infinite-place archimedean analysis and global automorphic cuspform/AP inputs for `PartsIItoVAsymptoticObligation 18480 9239` remain explicitly separated below.

---

## 1. Check Summary & Provenance

| Gate / Check | Command / Target | Observed Result |
|---|---|---|
| `fvlt-fourier v0.11.0` unit suite | `python -m unittest prop5_2_tuple_tests.py -v` in `fvlt_fourier_mcp_v0_11_0_20261203` | `8` tests `OK` in `0.011s` |
| Finite doubling inspector suite | `run_doubling_inspector.py` -> `evidence/doubling_inspector_results.json` | `5` cases (`58,817` B, `2,763` lines, `5473155983ff580479a66fbe31bdfccb1d458e94c7043f987cc2d64045a6267e`): `4/4` positive `equal`/`holds` (`l1_off <= 0.484848484848 < 0.5`), `1/1` negative control `unequal` |
| Lean `4.35.0` `27`-module replay | `run_27mod_replay.py` (`nucleus`, `task-18682`, exit `0`) -> `REPLAY_27MOD.txt` | `4` standard-axiom `#print axioms` checks (`[propext, Classical.choice, Quot.sound]`); `27/27` `Kernel replay PASS` (`25` Tier A + `LiuTierBMechanisms` + `LiuDoublingSeesawFinite`); `1,630` B (`0b8d0be1522f878bf49768280ac34292684500532e2f7d16555a6bcb722a959a`) |
| Local verification & immutability | `verify_release.py` | Exit `0`; `0` errors across all `10` prior immutable manifests (`v0_5` `19`, `bridge` `6`, `deep_core` `9`, `padic_cartan` `9`, `operator_symmetry` `9`, `scale_budget_audit` `9`, `membrane` `7`, `LIU_TIER_A_20261203` `45`, `RH_LIU_TIER_B_MECHANISMS_v0_1_20261203` `9`, `RH_LIU_TIER_A_B_UNIFIED_REPLAY_v0_1_20261203` `6`) |

---

## 2. Non-Synthetic $\mathbb{Q}(i)$ Finite Weil Models via `Prop5_2TupleInspector`

Every model builds source Haar Gram $H = w_0^{-1} I$, target box Gram $G = B_\xi^{-1} I$, theta lift $(A f)(x) = w_0^{-1} \sum_g \overline{\chi(g)} \Phi(x g) f(g)$, doubling convolution kernel $K(u) = \overline{\chi(u)} \sum_{x \in \mathcal{O}} \overline{\Phi(x)} \Phi(x u)$, $C = K(1)$, comparison $V_{g_1, g_2} = K(g_1^{-1} g_2) / C$, and return $B = (C / (w_0 B_\xi)) V$ **independently** over exact $\mathbb{Q}(i)$ rationals (`summarize_doubling.py`):

| Case Name | Group ($w_0$) & Box ($B_\xi$) | Target Dim | Doubling $C$ | $V = I$? | $\ell^1_{\mathrm{off}}$ Ratio | `weighted_gram` | `adjoint_return` | `gc2` |
|---|---|---|---|---|---|---|---|---|
| `u1_p5_point_support` | $U(1)/\mathbb{F}_5$, $w_0=4, B_\xi=125$ | `8` | `1` | `True` | `0.0` | `equal` | `equal` | `holds` |
| `u1_p5_offdiag_perturbed` | $U(1)/\mathbb{F}_5$, $w_0=4, B_\xi=125$ | `8` | `35/32` | `False` | `0.458034844054` | `equal` | `equal` | `holds` |
| `u1_p5_broken_invariance_control` | $U(1)/\mathbb{F}_5$, $w_0=4, B_\xi=125$ | `7` (broken) | `35/32` | `False` | `0.458034844054` | `unequal` | `unequal` | `holds` |
| `gl2_f2_point_support` | $\mathrm{GL}_2(\mathbb{F}_2) \cong S_3$, $w_0=6, B_\xi=64$ | `6` | `1` | `True` | `0.0` | `equal` | `equal` | `holds` |
| `gl2_f2_nonabelian_perturbed` | $\mathrm{GL}_2(\mathbb{F}_2) \cong S_3$, $w_0=6, B_\xi=64$ | `6` | `33/32` | `False` | `0.484848484848` | `equal` | `equal` | `holds` |

- All `4` positive models satisfy `marked_independent=True`, `extends_to_basis=True`, `first_arrow.injective_on_marked_span=True`, and `return.injective_on_marked_span=True`.
- Negative control `u1_p5_broken_invariance_control` drops `(0, 2)` from $\mathcal{O}$ (`target_dim = 7`), breaking right-$G$ invariance; `Prop5_2TupleInspector` flags `first_difference = {'row': 'g_1', 'column': 'y1', 'lhs': ['1/500', '1/2000'], 'rhs': ['17/8000', '0']}`.

---

## 3. Arbitrary-Rank Lean `4.35.0` Theorems (`LiuDoublingSeesawFinite.lean`, `27`-Module Tower)

Pinned build: Lean `4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `Verified.olean` `34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`. Four arbitrary-rank theorems (for any finite group `G`, any finite right `G`-set `O` with bijective action `act · g : O ≃ O`, any unitary `χ : G →* ℂ`, any `Φ : O → ℂ`):

1. `LiuDoublingSeesaw.finite_doubling_seesaw_gram`: Proves both $w_0^2 \langle A f_1, A f_2 \rangle = C \langle f_1, V f_2 \rangle$ and Liu's normalized Haar/box identity $w_0 (B_\xi^{-1} \langle A f_1, A f_2 \rangle) = (C / B_\xi)(w_0^{-1} \langle f_1, V f_2 \rangle)$.
2. `LiuDoublingSeesaw.point_support_gives_identity_comparison`: Proves Liu `§34.2.1` left-inverse trivial-stabilizer reduction: $\Phi = \mathbf{1}_{x_0}$ implies $C = 1$, $V = \mathrm{id}$, and $w_0^2 \langle A f_1, A f_2 \rangle = \langle f_1, f_2 \rangle$.
3. `LiuDoublingSeesaw.convolution_perturbation_bound_of_offdiag_l1`: Decomposes $V f - f = \sum_{u \in G} c_u R_u f$ using isometric right-translations $R_u$ on `EuclideanSpace ℂ G`, proving $\|V f - f\| \le \tfrac{1}{2}\|f\|$ whenever $\sum_{u \ne 1} \|K(u)\| \le \tfrac{1}{2}\|C\|$ ($C \ne 0$).
4. `LiuDoublingSeesaw.first_arrow_injective_of_finite_doubling`: Feeds theorems (1) and (3) directly into `LiuTierBMechanisms.first_arrow_injective_of_perturbation` to conclude `Function.Injective V ∧ Function.Injective A ∧ Function.Injective B`.

---

## 4. Eyes on the Prize (RH/GRH): What This Closes vs. What Remains

1. **What Is Now Mechanically Closed (Verified Across All `27` Lean Modules / `45` Audited Declarations):**
   - **Part VI / Sernau Reduction (`v0_5` + `LiuSpan`):** Conditional closure from `PartsIItoVAsymptoticObligation 18480 9239` to RH (`0` `sorry`).
   - **Tier A Adapters (`LIU_TIER_A_20261203`):** Coordinatewise semilinear `Prop 7.10` normalization and tuple-retaining `Prop 5.2` product-formula adapter (`Nucleus == Membrane`).
   - **Tier B Algebraic & Finite-Group Mechanisms (`LiuTierBMechanisms` + `LiuDoublingSeesawFinite`):** Scale budgets (`ScaleBudgetFeasibility`), `§20.3.3` Hecke-product colength, `Prop 22.1` submodule Smith clearing, `§38.3` `RT1` valuation bounds, `§44.1` `(GC1) ⇒ (GC2)` zero-kernel induction, and arbitrary-rank finite-group Weil doubling seesaw $\to \ell^1$ perturbation $\to$ unconditional injectivity of `(V, A, B)` — confirmed concretely on both abelian ($U(1)/\mathbb{F}_5$) and non-abelian ($\mathrm{GL}_2(\mathbb{F}_2)$) $\mathbb{Q}(i)$ finite models via `Prop5_2TupleInspector`.
2. **What Genuinely Remains Open for Unconditional RH (`PartsIItoVAsymptoticObligation 18480 9239`):**
   - **Archimedean & Infinite-Adelic Doubling Unfolding:** Extending the finite-group $w_0, B_\xi$ seesaw from finite bijective right $G$-sets `O` to Liu's archimedean Schwartz–Bruhat / Harish–Chandra $\lambda$-weight integrals on the unitary Shimura manifold (`§34.2.2–§34.2.3`) and deriving Liu's explicit `η/(1-η) < 1/2` spectral bound (`§34.2`, `Prop 34.1`) plus single-lift injectivity (`Prop 39.1`, `§41.1.6`) on the infinite-dimensional adelic automorphic space.
   - **Concrete Automorphic Cuspform Family & Local Gauges (`§§6, 20.3–22.3`, `Prop 21.1`):** Constructing $U_g(S) = P_g(S)$ satisfying the common $p$-adic integral gauge across all prime-to-$p$ twists and proving the unscaled archimedean norm lower bound $b_p \ge \exp(x^\varepsilon)$.
   - **Actual `RT1` Period-Ratio Evaluation & Integral Transport (`§§38.1, 38.4, 44.3`):** Instantiating `rt1_period_ratio_bounds` on Liu's actual period ratios and clearing class representatives simultaneously (`C9`).
   - **Global Eventual Marked Petersson Datum & AP Remainders:** Uniform instantiation across all sufficiently large $y \ge X_0$ matched with actual AP remainders for $d \equiv 9239 \pmod{18480}$ (`PartsIItoVAsymptoticObligation 18480 9239`, zero RH/GRH assumptions).
