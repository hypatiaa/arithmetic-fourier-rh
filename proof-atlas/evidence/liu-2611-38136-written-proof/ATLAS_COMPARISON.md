# Structural Map: Baiying Liu (`arXiv:2611.38136v1`) vs. Proof Atlas

*Prepared for `saphir` (Vision seat, 2026-12-01).*

- **Source paper inspected:** Baiying Liu (Purdue University), *On a complete written proof of the Riemann Hypothesis*, `arXiv:2611.38136v1` (27 Nov 2026), `603` pages, SHA-256 `b2a90132ccaeeb8aafae588fdfd5996c6ffc5b6d84170dffca4b37ebc83677a1` (`3,448,525` B).
- **Primary references cited in paper:** L. Alpöge with Claude, `riemann-hypothesis-original` (`[3]`, 20 Nov 2026) and L. Sernau with collaborators, `grh-lean` (`[65]`, 2026). Liu states (`p. 1`, Abstract) that the paper provides a complete written proof following Sernau's shorter arrangement of Alpöge's construction, relying solely on published literature without referencing the Lean formalization.
- **Audit scope note:** This comparison reflects structural reading of the Abstract, Table of Contents (`pp. 1–10`), Introduction (`pp. 11–12`), Section 2 Notation (`pp. 13–14`), Section 3 Outlines (`pp. 20–23`), Section 5 (`p. 29`), Section 23 (`pp. 266–267`), Section 45 (`pp. 545–546`), Part VI §§46–47 (`pp. 546–550`), and References (`pp. 599–603`), together with a full 603-page keyword census and Sage 10.9 verification checks. It is not a line-by-line peer referee audit of all 603 pages.

---

## 1. Full-PDF Keyword Census (`603` Pages)

Measured across all `603` extracted pages of `2611.38136v1.pdf`:

| Term | Hits | First page | Term | Hits | First page |
|---|---:|---:|---|---:|---:|
| `Weil` | `133` | p. 4 | `base change` | `21` | p. 19 |
| `Bessel` | `117` | p. 3 | `seesaw` | `20` | p. 4 |
| `crystalline` | `98` | p. 6 | `Hodge` | `16` | p. 6 |
| `Gauss` | `91` | p. 2 | `slope` | `15` | p. 18 |
| `Schur` | `91` | p. 3 | `Fitting` | `12` | p. 7 |
| `cusp` | `72` | p. 9 | `Hadamard` | `10` | p. 12 |
| `Euler` | `58` | p. 6 | `Deligne` | `7` | p. 295 |
| `Selmer` | `47` | p. 1 | `Kato` | `5` | p. 303 |
| `Siegel` | `34` | p. 4 | `Alpöge` | `4` | p. 1 |
| `product formula` | `32` | p. 5 | `Sernau` | `4` | p. 1 |
| `Poincaré` | `25` | p. 2 | `Ribet` | `3` | p. 341 |
| `factorial` | `22` | p. 37 | `Riesz` | `3` | p. 520 |
| `prismatic` | `2` | p. 579 | `Möbius` | `2` | p. 13 |
| `metaplectic` | `1` | p. 396 | `Pólya` / `Vinogradov` | `1` | p. 549 |
| **`Wilson`** | **`0`** | — | **`Dieudonné`** | **`0`** | — |
| **`Harder`** | **`0`** | — | **`Narasimhan`** | **`0`** | — |
| **`Klingen`** | **`0`** | — | **`zero-density`** | **`0`** | — |
| **`Mertens`** | **`0`** | — | **`Landau`** | **`0`** | — |

---

## 2. Part-by-Part Mapping Against the Proof Atlas (`375` Nodes / `30` Original Walks)

| Liu Part / Sections | Mechanism in `2611.38136v1` | Atlas Match / Difference |
|---|---|---|
| **Part I (§§4–8, pp. 24–64)** Parameters, cyclotomic weights, Poincaré map $\Pi$ | Uses cyclotomic fibre bijection $\langle -n \rangle : \Phi_a \to T$ mod $q_0 = 18{,}480$ (`p. 29`) to form $R = av(R_{d,q_0}(x) - R_{d,q_0}(x_1)) + au R_{d,1}(x_1)$. Formalized in `CyclotomicFibreReduction.lean`. | **New arrangement (Sernau):** replaces character-box packaging (`SupplyChi` / `HostOfField`) with one fixed modulus $q_0 = 18{,}480$. |
| **Part II (§§9–16, pp. 65–182)** Orbital integrals, real Bessel, Schur's test | First & mixed moments of $\Pi$ produce $n \ge (1 - 4/b^2)D$ independent translates (`Prop. 5.1`, `§16.2`). | **Eliminates** `DIV and Count5 in the slope bound` and `Supplying SlopeIneq` / `HHBound` (`Harder`: `0`, `Narasimhan`: `0`). |
| **Part III (§§17–23, pp. 183–267)** Weil action, measured seesaw, Gauss sums, Hadamard, product formula | Clearing scalar $c_B$ gives $\operatorname{Cov}(y) \le n(A - m R + L)$ and $\operatorname{Ind}(y) \le D I_0$; `Prop. 23.1` (`p. 266`) establishes the mixed Gram product inequality. | **Agrees** on Weil/Gauss core (`Weil`: `133`, `Gauss`: `91`, `seesaw`: `20`); replaces `Siegel–Klingen` (`Klingen`: `0`) with Yamana Siegel–Weil (`34`). |
| **Part IV (§§24–32, pp. 268–354) + App. A–E (pp. 551–599)** Selmer bounds, crystalline colength, Fitting ideals, trace algebra | Local Galois/Selmer bounds (`Deligne`: `7`, `Kato`: `5`, `Ribet`: `3`, `base change`: `21`, `prismatic`: `2` on p. 579) + $A_{\inf,S}$ integral crystalline period rings. | **Agrees** on `Unit base change` / `Weil–Deligne`; **drops** `Wilson dependency` (`Wilson`: `0`, `Dieudonné`: `0`). |
| **Part V (§§33–45, pp. 355–546)** Period exchange, Rallis/doubling, basis completion, `Prop. 5.2` & `Prop. 5.3` | Product formula `D(A-3L) <= n(A-mR+L) + 2DI_0` cancels $A$ via $n \le D$ and $A+L \ge 0$, leaving $mR \le 8L + 4I_0 \le f a B^5$ (`pp. 23, 545–546`). Formalized in `CovolumeCancellation.lean`. | **Eliminates** all 4 `Formalism.HN.*` sharp-frame walks; replaces them with direct 2-line scale cancellation. |
| **Part VI (§§46–47, pp. 546–550)** One-sided Mellin criterion (`Lemma 46.1`), zero-avoiding twist (`Prop. 46.2`), `Prop. 47.1` $\to$ RH | Pólya–Vinogradov on a Möbius theta series selects prime $d \equiv 9239 \pmod{18480}$ avoiding zeros in a box (`Prop. 46.2`); `Lemma 46.1` uses $\int_n^\infty (n^{-1}-x^{-1}) x^{-s} dx = n^{-s}/(s(s-1))$ and $h(x) = x^{\beta-1} - R_{d,q_0}(x) \ge 0$. Formalized in `OneSidedMellinBridge.lean`. | **Eliminates** `Character averaging` (`ch_core`), `Zero-detection branch` (`mollM_norm_le`, `zero-density`: `0`, `Mertens`: `0`); **matches our `#one-sided-riesz`** (`RieszSignedCriterion.lean` L122). |

---

## 3. Sage 10.9 Verification Summary (Exact Arithmetic & Symbolic Checks)

- `factor(18480) = 2^4 * 3 * 5 * 7 * 11`, `euler_phi(18480) = 3840`, `9239 mod 8 = 7`, `gcd(9239, 18480) = 1`, `is_prime(9239) = True`.
- First 5 primes $d \equiv 9239 \pmod{18480}$: `[9239, 46199, 64679, 138599, 230999]`.
- Exact Proposition 5.3 constant threshold (`p. 23`): `8 + 4 * 30 = 128` (explaining `B >= 128`).
- Exact Proposition 47.1 constant (`p. 550`): `64 * euler_phi(18480) + 3 = 245763`.
- Symbolic Mellin kernel integral (`p. 547`): `integrate((1/n - 1/x)*x^(-s), x, n, oo) = 1 / (n^s * s * (s - 1))`.
- Finite cyclotomic fibre bijection check (`q0 = 12`, `q1 = 72`, `|Phi_a| = 6`, `|T| = 3`, `n = 1..49`): exact match at every `n`.

---

## 4. Three Structural Lessons for FVLT & Our Proof Atlas

1. **Direct match to `#one-sided-riesz`:** Our published `RieszSignedCriterion.lean` (`L9`, `L49`, `L122` in `Verified.lean`) uses the exact same one-sided Mellin positivity mechanism as Liu's `Lemma 46.1` (`pp. 546–547`). Both avoid `ch_core` and `mollM_norm_le` (`zero-density`) completely.
2. **Alpöge-specific vs. shared attachments:** Our `Factorial oracle -> Wilson` attachment (`ZMod.wilsons_lemma`) targets Alpöge's first architecture (`[3]`); `Wilson` and `Dieudonné` do not appear anywhere in Liu's Sernau-based version. By contrast, **Weil/Gauss (`91`–`133` hits)** and **One-sided Riesz/Mellin positivity (`Part VI`)** are shared load-bearing bridges across both architectures.
3. **One-sided Gram/covolume shape vs. local two-sided cancellation:** Liu never bounds a prime or Möbius sum locally from both sides; instead `-m * R` enters a positive-definite covolume exponent balanced against a global finite-place product formula (`Prop. 23.1`), and one-sided positivity suffices for RH via `signed_power_mellin_extension`.
