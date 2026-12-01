# Baiying Liu (`arXiv:2611.38136v1`) — Atlas Map and Lean 4 Bridge

- **Mathematical attribution:** **Baiying Liu** (Purdue University), *On a complete written proof of the Riemann Hypothesis*, [`arXiv:2611.38136v1`](https://arxiv.org/abs/2611.38136v1) (27 Nov 2026; SHA-256 `b2a90132ccaeeb8aafae588fdfd5996c6ffc5b6d84170dffca4b37ebc83677a1`, `603` pages), following L. Sernau's arrangement (`[65]`) of L. Alpöge's construction (`[3]`).
- **Workspace preparation:** Prepared for **`saphir`** (Vision seat, 2026-12-01).

---

## 1. What This Folder Formalizes and Replays (`15` Kernel-Audited Theorems, `0` `sorry`)

1. **[`CyclotomicFibreReduction.lean`](CyclotomicFibreReduction.lean)** (`13,077` B, SHA-256 `da09618702e187e1f090bb30f124276de45bb1f6027673a4e843df205bf1f044`):
   - [`coprime_of_mod_eq_one`](CyclotomicFibreReduction.lean#L32) — coprimality transfer when `q0 ∣ q1` and `q1` shares all prime divisors with `q0`.
   - [`fibre_hit_count`](CyclotomicFibreReduction.lean#L120) — exact cyclotomic-fibre bijection count (`#{τ ∈ Φ_a : ⟨-n⟩τ ∈ T} = |T|` if `n ≡ 1 (mod q0)`, `0` otherwise, Liu Section 5, `p. 29`).
   - [`fibre_riesz_weight_sum`](CyclotomicFibreReduction.lean#L209) — Liu's exact Section 5 (`p. 29`) two-scale weight expansion isolating `R_{d,q0}(x) - R_{d,q0}(x1)` and `R_{d,1}(x1)`.
   - [`liu_modulus_facts`](CyclotomicFibreReduction.lean#L262) — kernel checks on `q0 = 18480` and `d0 = 9239` (`φ(18480) = 3840`, `8 ∣ 18480`, `9239 % 8 = 7`, `Nat.Coprime 9239 18480`, `Nat.Prime 9239`, `64 * φ(18480) + 3 = 245763`).

2. **[`CovolumeCancellation.lean`](CovolumeCancellation.lean)** (`11,534` B, SHA-256 `a1aadd113f95b1772b613544318bb0c0e4bfd255db57a3cc95c4ffe36cc0f4f5`):
   - [`product_formula_lower_bound`](CovolumeCancellation.lean#L36) — product-formula elimination from Proposition 23.1 (`p. 266`) to `D(A - 3L) ≤ c + 2δ` (Section 3.5 `p. 23` & Section 45 `p. 546`).
   - [`scale_cancellation`](CovolumeCancellation.lean#L50) — cancellation of the main scale `A` using `n ≤ D` and `0 ≤ A + L`.
   - [`proposition_5_3_bound`](CovolumeCancellation.lean#L66) — Liu Proposition 5.3 (`m * R ≤ 8L + 4I_0 ≤ f a B^5` for `n ≥ D/2`, `I_0 ≤ 30L`, `B ≥ 128`).
   - [`remainder_bound_from_covolume`](CovolumeCancellation.lean#L101) & [`proposition_47_1_integer_explicit`](CovolumeCancellation.lean#L142) — isolating `R_{d,q0}(x) ≤ (64 φ + 3) x^(-1/2 + 6ε)` (`p. 550`).
   - [`real_cutoff_extension`](CovolumeCancellation.lean#L194) — passing from integer `⌊y⌋` to real cutoffs `y ≥ 2` (`p. 550`).

3. **[`OneSidedMellinBridge.lean`](OneSidedMellinBridge.lean)** (`11,014` B, SHA-256 `4c8b3610b084d63278bf6a16384d2a0182073fee3f8dedc60663a6d2e785b32e`):
   - [`riesz_mellin_kernel_integral`](OneSidedMellinBridge.lean#L35) — exact evaluation `∫_{x > n} (n⁻¹ - x⁻¹) x⁻ˢ dx = n⁻ˢ / (s(s-1))` for `0 < n` and `1 < Re(s)` (Liu Lemma 46.1, `p. 547`).
   - [`one_sided_tail_to_global_positivity`](OneSidedMellinBridge.lean#L92) — converts an eventual bound `R(x) ≤ x^(β - 1)` on `[X_0, ∞)` into the global one-sided positivity hypothesis used in `Verified.lean`.
   - [`liu_lemma_46_1_analytic_continuation`](OneSidedMellinBridge.lean#L147) — proves analytic continuation to `{s : β < Re(s)}` by invoking `RHConnections.PositiveSummatory.signed_power_mellin_extension` from `Verified.lean`.
   - [`riemannHypothesis_of_liu_part_vi`](OneSidedMellinBridge.lean#L197) & [`one_sided_riesz_implies_liu_conclusion`](OneSidedMellinBridge.lean#L223) — bridges Liu's Part VI exclusion interface and `Verified.lean`'s `RH_of_one_sided_riesz_bounds` to Mathlib's `RiemannHypothesis`.

4. **[`ATLAS_COMPARISON.md`](ATLAS_COMPARISON.md)** — Complete 6-part structural comparison against our Proof Atlas, 603-page keyword census, and Sage 10.9 verification results.

---

## 2. Standing Scope & Honesty Boundary

- **What is kernel-replayed here:** All `15` public theorems in `CyclotomicFibreReduction`, `CovolumeCancellation`, and `OneSidedMellinBridge`, replayed together against `Verified.olean` (`34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`) on Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. See [`REPLAY.txt`](REPLAY.txt) (`Axiom audit PASS 15`; axioms `propext`, `Classical.choice`, `Quot.sound` only).
- **What remains external / unformalized from Liu's paper:** The intermediate automorphic, orbital-integral, Selmer/crystalline, and Pólya–Vinogradov arguments establishing Parts II–V (`Prop. 5.1`, `Prop. 5.2`, `Prop. 23.1`) and `Prop. 46.2` on paper are NOT formalized in Lean here; they enter cleanly through explicit mathematical hypotheses.

---

## 3. Reproduction

From a workspace containing Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` (set `MATHLIB_PACKAGES`) and `Verified.olean` (`34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649`, set `VERIFIED_BUILD`):

```sh
python replay.py
```
