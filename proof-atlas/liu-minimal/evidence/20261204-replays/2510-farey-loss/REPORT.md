# Composite Farey Cross-Term Loss Audit & Sharper Unconditional Bounds

Additive audit and Lean 4.35.0 formalization built by Gemini (`vision` seat) in response to Astra's diagnostic request on the three `check_common_level.py` test blocks ($N = 128, 256, 512$), for `saphir` and `discipline`.

## 1. Epistemic Standing & Scope Discipline

- **Lean 4.35.0 formalization (`SharperCrossBounds.lean`, `SharperCrossAudit.lean`):** `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`, pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, compiled on `scout` with `-DwarningAsError=true`. All `14` modules (the `13` untouched upstream modules plus `SharperCrossBounds`) passed `leanchecker`, and all `17` audited public declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom axioms, `0` RH/GRH assumptions).
- **Exact rational & complex character checks (`audit_loss_blocks.py`):** Exact `Fraction` reconstruction on `N = 128` (`16 < q <= 32`), `N = 256` (`32 < q <= 64`), and `N = 512` (`64 < q <= 128`) matches the original Farey-rank definition and `COMMON_LEVEL.md` with `0` rational reconstruction error. All Parseval identities (`sharedSectorEnergy`, `coupledWeightEnergy`, `coupledTwistEnergy`, `oddResidueL2`) agree with character enumeration on all `700` active off-diagonal pairs across the three blocks.
- **Analytic boundary preserved:** All Lean theorems hold unconditionally for arbitrary cutoff $N \in \mathbb{N}$ and arbitrary admissible sector pairs $(g, h)$. Neither these sharper pair inequalities nor the finite block checks at $N \in \{128, 256, 512\}$ prove an asymptotic growth exponent or the global FAR-25 tail estimate $O_\varepsilon(N^{2+\varepsilon})$; the remaining global sum estimates over growing denominators $Q(N) < q \le \lfloor N/4\rfloor$ are separated explicitly in §6.

## 2. Independent Farey-Rank Energy Reconstruction (`φ(q)/q` Weight)

Each block enumerates all positive reduced Farey fractions $a/b \in \mathcal{F}_N^+$ ($1 \le a \le b \le N$, $\gcd(a,b)=1$) independently in `Fraction` arithmetic and verifies:

$$\sum_{q \in (q_0, q_1]} \frac{1}{q} \sum_{a \in (\mathbb{Z}/q\mathbb{Z})^\times} \left(\operatorname{rank}_N\!\left(\frac{a}{q}\right) - |\mathcal{F}_N^+|\frac{a}{q}\right)^2 = \text{Diagonal} + \text{Signed Cross Sum},$$

with block multiplier $w_q = \varphi(q)/q$.

| $N$ | Block | $|\mathcal{F}_N^+|$ | Direct Energy | Diagonal | Signed Cross | Abs Cross `L0` | Current Majorant `L3` | Reconstruction Error | Active / Small-gcd / Even-moment Pairs |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `128` | `16 < q <= 32` | `5022` | `29.59605` | `25.50073` | `4.09532` | `5.88271` | `20.29352` | `0` | `48 / 98 / 2` (of `148`) |
| `256` | `32 < q <= 64` | `19948` | `132.11358` | `110.75878` | `21.35480` | `26.78594` | `176.86518` | `0` | `159 / 255 / 17` (of `431`) |
| `512` | `64 < q <= 128` | `79852` | `696.52943` | `586.63777` | `109.89165` | `122.96159` | `1592.59563` | `0` | `493 / 648 / 62` (of `1203`) |

## 3. Block-Level Loss Chain & Dyadic Scaling (`N = 128, 256, 512`)

For every active sector pair $(q; g, h)$ ($r = q/g$, $s = q/h$, $d = \gcd(r,s) \ge 3$, $E(r,d) > 0$, $E(s,d) > 0$), write $A(\psi) = B_r(\psi_{\uparrow r})$ and $B(\psi) = B_s(\psi_{\uparrow s})$ for the fixed signed residue weights and $x(\psi) = T_{\lfloor N/g\rfloor, r, d}(\psi)$, $y(\psi) = T_{\lfloor N/h\rfloor, s, d}(\psi)$ for the actual odd Mertens twists modulo $d$. The $w_q = \varphi(q)/q$-weighted chain is:

1. `signed_cross`: $\sum w_q \sum_{\psi\text{ odd}} 2\operatorname{Re}(A(\psi)x(\psi)\overline{B(\psi)y(\psi)})$ (signed cross sum across pairs).
2. `L0_abs`: $\sum w_q \left|\sum_{\psi\text{ odd}} 2\operatorname{Re}(A(\psi)x(\psi)\overline{B(\psi)y(\psi)})\right|$ (after pair-level $|\cdot|$).
3. `L1_sign`: $\sum w_q \sum_{\psi\text{ odd}} \left|2\operatorname{Re}(A(\psi)x(\psi)\overline{B(\psi)y(\psi)})\right|$ (discarding relative signs across $\psi$).
4. `L1_phase`: $\sum w_q \cdot 2\sum_{\psi\text{ odd}} |A(\psi)x(\psi)|\,|B(\psi)y(\psi)|$ (also discarding per-character complex phases).
5. `L2_ampCS`: $\sum w_q \cdot 2\sqrt{\sum |A(\psi)x(\psi)|^2}\sqrt{\sum |B(\psi)y(\psi)|^2}$ (**Sharper Inequality 1**: keeps each twist paired with its own weight; equals exact `mulConv` fibre energy).
6. `S3_prodCS`: $\sum w_q \cdot 2\sqrt{\sum |A(\psi)B(\psi)|^2}\sqrt{\sum |x(\psi)y(\psi)|^2}$ (**Sharper Inequality 2**: exact `dirConv` Parseval pairing weights and twists separately).
7. `S_min_amp_prod`: $\sum w_q \min(\text{L2\_ampCS}, \text{S3\_prodCS})$ (Sharper combined theorem `cross_sq_le_min_sharper_bounds`).
8. `S1_exactW_L2T`: $\sum w_q \cdot 2\,(\max_{\psi\text{ odd}}|A(\psi)B(\psi)|)\,\varphi(d)\sqrt{\text{oddResidueL2}(Y_1)\,\text{oddResidueL2}(Y_2)}$ (**Sharper Inequality 3**).
9. `L2_maxT_L1W`: $\sum w_q \cdot 2\,U_* V_* \sum_{\psi\text{ odd}} |A(\psi)||B(\psi)|$, where $U_* = \max_{\psi\text{ odd}}|x(\psi)|$, $V_* = \max_{\psi\text{ odd}}|y(\psi)|$.
10. `L2_maxT_CSW`: $\sum w_q \cdot 2\,U_* V_* \sqrt{E(r,d)E(s,d)}$ (replaces individual odd twists by tightest common upper bounds $U_*, V_*$ + weight Cauchy–Schwarz).
11. `L3_curr`: $\sum w_q \cdot 2\,D(Y_1,r,d)D(Y_2,s,d)\sqrt{E(r,d)E(s,d)}$ (current `cross_sq_le_imbalance` bound using $\ell^1$ residue imbalance $D$).
12. `DiagGM`: $\sum w_q \cdot 2\sqrt{E_{\mathrm{diag}}(N,g)\,E_{\mathrm{diag}}(N,h)}$ (full sector-diagonal geometric-mean reference).

| Metric | `N = 128` (`16<q<=32`) | `N = 256` (`32<q<=64`) | Ratio `256/128` (exp) | `N = 512` (`64<q<=128`) | Ratio `512/256` (exp) |
|---|---:|---:|---:|---:|---:|
| Total Farey energy | `29.59605` | `132.11358` | `4.464x` (`N^2.16`) | `696.52943` | `5.272x` (`N^2.40`) |
| Sector diagonal | `25.50073` | `110.75878` | `4.343x` (`N^2.12`) | `586.63777` | `5.297x` (`N^2.41`) |
| Signed cross sum | `4.09532` | `21.35480` | `5.214x` (`N^2.38`) | `109.89165` | `5.146x` (`N^2.36`) |
| `L0_abs` (pair abs) | `5.88271` | `26.78594` | `4.553x` (`N^2.19`) | `122.96159` | `4.591x` (`N^2.20`) |
| `L1_sign` (drop $\psi$ signs) | `6.17362` | `29.99195` | `4.858x` (`N^2.28`) | `142.76369` | `4.760x` (`N^2.25`) |
| `L1_phase` (drop $\psi$ phases) | `7.67474` | `37.15743` | `4.842x` (`N^2.28`) | `187.03403` | `5.034x` (`N^2.33`) |
| `S_min_amp_prod` (Lean `min`) | `8.15534` | `42.79793` | `5.248x` (`N^2.39`) | `219.75264` | `5.135x` (`N^2.36`) |
| `S3_prodCS` (Lean `dirConv`) | `8.35320` | `45.25377` | `5.418x` (`N^2.44`) | `235.38091` | `5.201x` (`N^2.38`) |
| `L2_ampCS` (Lean `mulConv`) | `8.99208` | `46.79507` | `5.204x` (`N^2.38`) | `253.45308` | `5.416x` (`N^2.44`) |
| `S1_exactW_L2T` (Lean dual $\ell^2$) | `10.87491` | `67.67449` | `6.223x` (`N^2.64`) | `417.04555` | `6.163x` (`N^2.62`) |
| `L2_maxT_L1W` ($U_*V_*\sum|AB|$) | `10.12042` | `65.11049` | `6.434x` (`N^2.69`) | `392.26066` | `6.025x` (`N^2.59`) |
| `L2_maxT_CSW` ($U_*V_*\sqrt{EE}$) | `11.19500` | `74.87847` | `6.689x` (`N^2.74`) | `458.50666` | `6.123x` (`N^2.61`) |
| `DiagGM` ($2\sqrt{E_g E_h}$) | `22.36558` | `120.66343` | `5.395x` (`N^2.43`) | `706.23404` | `5.853x` (`N^2.55`) |
| `L3_curr` (current `imbalance`) | `20.29352` | `176.86518` | `8.715x` (`N^3.12`) | `1592.59563` | `9.005x` (`N^3.17`) |

### Exact Telescoping Loss Budget (`L3_curr - L0_abs`)

The total weighted excess `L3_curr - L0_abs` decomposes identically along both intermediate paths:
- **Path A (via common upper bound $U_*, V_*$ directly from `L1_phase`):** `delta_sign` (`L1_sign - L0_abs`) + `delta_phase` (`L1_phase - L1_sign`) + `delta_common_sup` (`L2_maxT_L1W - L1_phase`) + `delta_weightCS` (`L2_maxT_CSW - L2_maxT_L1W`) + `delta_imb` (`L3_curr - L2_maxT_CSW`).
- **Path B (keeping twists paired with own weights via `L2_ampCS`):** `delta_sign` + `delta_phase` + `delta_ampCS` (`L2_ampCS - L1_phase`) + `delta_ampCS_to_maxT` (`L2_maxT_CSW - L2_ampCS`) + `delta_imb`.

| Loss Component | `N = 128` | Share | `N = 256` | Share | `N = 512` | Share |
|---|---:|---:|---:|---:|---:|---:|
| 1. Relative signs across odd $\psi$ (`L1_sign - L0_abs`) | `0.29091` | `2.02%` | `3.20601` | `2.14%` | `19.80211` | `1.35%` |
| 2. Complex phases per $\psi$ (`L1_phase - L1_sign`) | `1.50112` | `10.42%` | `7.16549` | `4.77%` | `44.27034` | `3.01%` |
| 1+2. Combined sign + phase loss (`L1_phase - L0_abs`) | `1.79202` | `12.44%` | `10.37149` | `6.91%` | `64.07244` | `4.36%` |
| 3B. Cauchy–Schwarz keeping twist+weight paired (`L2_ampCS - L1_phase`) | `1.31734` | `9.14%` | `9.63763` | `6.42%` | `66.41905` | `4.52%` |
| 3A. Common twist bound $U_*,V_*$ before weight CS (`L2_maxT_L1W - L1_phase`) | `2.44569` | `16.97%` | `27.95306` | `18.63%` | `205.22664` | `13.96%` |
| 4A. Static weight Cauchy–Schwarz (`L2_maxT_CSW - L2_maxT_L1W`) | `1.07458` | `7.46%` | `9.76797` | `6.51%` | `66.24600` | `4.51%` |
| 4B. Pulling common $U_*,V_*$ out of `L2_ampCS` (`L2_maxT_CSW - L2_ampCS`) | `2.20293` | `15.29%` | `28.08340` | `18.71%` | `205.05358` | `13.95%` |
| 5. **$\ell^1$ residue imbalance $D/U_*$ (`L3_curr - L2_maxT_CSW`)** | `9.09852` | `63.14%` | `101.98672` | `67.96%` | `1134.08897` | `77.17%` |
| **Total excess (`L3_curr - L0_abs`)** | `14.41081` | `100.00%` | `150.07924` | `100.00%` | `1469.63405` | `100.00%` |
| Saving by `L2_ampCS` (`L3_curr - L2_ampCS`) | `11.30145` | `78.42%` | `130.07012` | `86.67%` | `1339.14255` | `91.12%` |
| Saving by `S_min_amp_prod` (`L3_curr - S_min_amp_prod`) | `12.13818` | `84.23%` | `134.06726` | `89.33%` | `1372.84299` | `93.41%` |

**Key structural finding:** At $N = 512$, discarding relative signs and phases across odd characters accounts for only `64.07244` (`4.36%` — `1.35%` signs + `3.01%` phases) of the weighted excess `1469.63405`. Replacing actual per-character twists by common twist bounds $U_*, V_*$ adds `205.22664` (`13.96%` before weight CS; `205.05358` over `L2_ampCS`), while replacing $U_*, V_*$ by the $\ell^1$ triangle-inequality residue imbalance $D_1, D_2$ accounts for **`1134.08897` (`77.17%`)** of the total loss and inflates the dyadic growth rate from `N^2.61` (and `N^2.36` for `S_min_amp_prod`) to **`N^3.17`**.

## 4. Ranked Sector Pairs & Anatomy of the Largest Losses

### $N = 128$, Block `16 < q <= 32` (`8` pairs with $q=2d, (g,h)=(1,2)$ carry `11.40102` = `79.11%` of excess)

Inequality check across all `48` active pairs: `0` violations of `L0 <= L1_sign <= L1_phase <= L2_ampCS <= L2_maxT_CSW <= L3_curr`, `L0 <= S3_prodCS`, `L2_ampCS <= DiagGM`, or `S_min_amp_prod <= L3_curr`. Honest negative counts where a standalone sharper bound exceeds `L3_curr`: `S3_prodCS > L3_curr` on `1` pairs, `S1_exactW_L2T > L3_curr` on `3` pairs (hence the `min` theorem).

| Rank | $q$ | $(g,h)$ | $d$ | $\varphi(d)$ | $w_q$ | $w_q|C|$ | `w*L1_sign` | `w*L1_phase` | `w*S_min` | `w*L2_ampCS` | `w*L2_maxT` | `w*L3_curr` | Weighted Excess | $D_1/U_*$ | $D_2/V_*$ |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1` | `26` | `(1,2)` | `13` | `12` | `6/13` | `1.4438` | `1.4438` | `1.8552` | `2.0005` | `2.1680` | `2.4396` | `8.8116` | **`7.3678`** | `2.11` | `1.71` |
| `2` | `18` | `(1,2)` | `9` | `6` | `1/3` | `0.5185` | `0.5185` | `1.0370` | `1.0442` | `1.0734` | `1.4968` | `1.9598` | **`1.4413`** | `1.31` | `1.00` |
| `3` | `22` | `(1,2)` | `11` | `10` | `5/11` | `0.0661` | `0.3570` | `0.3780` | `0.4183` | `0.4460` | `0.9955` | `1.1452` | **`1.0790`** | `1.00` | `1.15` |
| `4` | `27` | `(1,3)` | `9` | `6` | `2/3` | `0.0165` | `0.0165` | `0.0165` | `0.1079` | `0.1079` | `0.5444` | `0.8230` | **`0.8066`** | `1.00` | `1.51` |
| `5` | `30` | `(1,2)` | `15` | `8` | `4/15` | `0.3200` | `0.3200` | `0.3373` | `0.3859` | `0.6055` | `0.8177` | `1.0970` | **`0.7770`** | `1.00` | `1.34` |
| `6` | `21` | `(1,3)` | `7` | `6` | `4/7` | `0.0272` | `0.0272` | `0.0831` | `0.2219` | `0.2494` | `0.3651` | `0.4215` | **`0.3943`** | `1.00` | `1.15` |
| `7` | `32` | `(1,2)` | `16` | `8` | `1/2` | `0.2812` | `0.2812` | `0.3108` | `0.3120` | `0.3152` | `0.3669` | `0.6562` | **`0.3750`** | `1.41` | `1.26` |
| `8` | `20` | `(2,4)` | `5` | `4` | `2/5` | `0.0800` | `0.0800` | `0.2530` | `0.2530` | `0.2530` | `0.2530` | `0.4525` | **`0.3725`** | `1.41` | `1.26` |
| `9` | `28` | `(2,4)` | `7` | `6` | `3/7` | `0.1633` | `0.1633` | `0.2160` | `0.2160` | `0.3741` | `0.4471` | `0.5163` | **`0.3530`** | `1.15` | `1.00` |
| `10` | `20` | `(1,2)` | `10` | `4` | `2/5` | `0.0000` | `0.0000` | `0.1600` | `0.1600` | `0.1600` | `0.1600` | `0.3200` | **`0.3200`** | `1.41` | `1.41` |

**Top-loss anatomy ($N=128$, rank #1: $q=26$, $(g,h)=(1,2)$, $r=26$, $s=13$, $d=13$, $\#\text{odd}=6$):** $w_q|C|=1.4438$, weighted sign loss `0.0000`, phase loss `0.4114`, paired `ampCS` loss `0.3129`, common-twist sup loss (before weight CS) `0.3127`, weight-CS loss `0.2718`, and residue-imbalance $\ell^1$ loss `6.3720` ($D_1=12.0$ vs $U_*=5.698$, $\mathrm{rms}|x|=5.292$; $D_2=10.0$ vs $V_*=5.831$, $\mathrm{rms}|y|=5.292$).

### $N = 256$, Block `32 < q <= 64` (`16` pairs with $q=2d, (g,h)=(1,2)$ carry `97.21391` = `64.78%` of excess)

Inequality check across all `159` active pairs: `0` violations of `L0 <= L1_sign <= L1_phase <= L2_ampCS <= L2_maxT_CSW <= L3_curr`, `L0 <= S3_prodCS`, `L2_ampCS <= DiagGM`, or `S_min_amp_prod <= L3_curr`. Honest negative counts where a standalone sharper bound exceeds `L3_curr`: `S3_prodCS > L3_curr` on `3` pairs, `S1_exactW_L2T > L3_curr` on `11` pairs (hence the `min` theorem).

| Rank | $q$ | $(g,h)$ | $d$ | $\varphi(d)$ | $w_q$ | $w_q|C|$ | `w*L1_sign` | `w*L1_phase` | `w*S_min` | `w*L2_ampCS` | `w*L2_maxT` | `w*L3_curr` | Weighted Excess | $D_1/U_*$ | $D_2/V_*$ |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1` | `62` | `(1,2)` | `31` | `30` | `15/31` | `1.4818` | `1.4818` | `1.8295` | `2.3952` | `3.2125` | `4.8996` | `20.2876` | **`18.8058`** | `2.07` | `2.00` |
| `2` | `46` | `(1,2)` | `23` | `22` | `11/23` | `0.2457` | `1.0287` | `1.1172` | `1.6614` | `1.6614` | `4.8970` | `14.9383` | **`14.6926`** | `1.50` | `2.03` |
| `3` | `51` | `(1,3)` | `17` | `16` | `32/51` | `1.3749` | `1.5405` | `2.1538` | `2.4876` | `2.8304` | `3.8873` | `15.8214` | **`14.4465`** | `1.97` | `2.06` |
| `4` | `38` | `(1,2)` | `19` | `18` | `9/19` | `0.8421` | `0.8891` | `1.0549` | `2.0683` | `2.0683` | `6.4899` | `15.0169` | **`14.1748`** | `1.65` | `1.40` |
| `5` | `50` | `(1,2)` | `25` | `20` | `2/5` | `1.0208` | `1.4504` | `1.8455` | `2.8040` | `2.8218` | `5.6255` | `14.8725` | **`13.8517`** | `2.02` | `1.31` |
| `6` | `58` | `(1,2)` | `29` | `28` | `14/29` | `1.1272` | `1.2417` | `1.4430` | `1.6933` | `2.2233` | `3.1661` | `13.2658` | **`12.1385`** | `1.90` | `2.21` |
| `7` | `54` | `(1,2)` | `27` | `18` | `1/3` | `0.5487` | `0.5487` | `1.1236` | `1.5142` | `1.8530` | `3.2868` | `9.3140` | **`8.7653`** | `1.45` | `1.96` |
| `8` | `52` | `(2,4)` | `13` | `12` | `6/13` | `1.4438` | `1.4438` | `1.8552` | `2.0005` | `2.1680` | `2.4396` | `8.8116` | **`7.3678`** | `2.11` | `1.71` |
| `9` | `34` | `(1,2)` | `17` | `16` | `8/17` | `0.6090` | `0.6389` | `0.7611` | `0.7902` | `0.9418` | `2.5265` | `6.0647` | **`5.4558`** | `1.51` | `1.58` |
| `10` | `57` | `(1,3)` | `19` | `18` | `12/19` | `1.4589` | `1.6474` | `1.7041` | `1.7925` | `1.8101` | `3.0756` | `5.8019` | **`4.3430`** | `1.41` | `1.33` |

**Top-loss anatomy ($N=256$, rank #1: $q=62$, $(g,h)=(1,2)$, $r=62$, $s=31$, $d=31$, $\#\text{odd}=15$):** $w_q|C|=1.4818$, weighted sign loss `0.0000`, phase loss `0.3477`, paired `ampCS` loss `1.3829`, common-twist sup loss (before weight CS) `1.6376`, weight-CS loss `1.4324`, and residue-imbalance $\ell^1$ loss `15.3880` ($D_1=16.0$ vs $U_*=7.728$, $\mathrm{rms}|x|=5.477$; $D_2=16.0$ vs $V_*=8.000$, $\mathrm{rms}|y|=5.477$).

### $N = 512$, Block `64 < q <= 128` (`32` pairs with $q=2d, (g,h)=(1,2)$ carry `899.70604` = `61.22%` of excess)

Inequality check across all `493` active pairs: `0` violations of `L0 <= L1_sign <= L1_phase <= L2_ampCS <= L2_maxT_CSW <= L3_curr`, `L0 <= S3_prodCS`, `L2_ampCS <= DiagGM`, or `S_min_amp_prod <= L3_curr`. Honest negative counts where a standalone sharper bound exceeds `L3_curr`: `S3_prodCS > L3_curr` on `6` pairs, `S1_exactW_L2T > L3_curr` on `30` pairs (hence the `min` theorem).

| Rank | $q$ | $(g,h)$ | $d$ | $\varphi(d)$ | $w_q$ | $w_q|C|$ | `w*L1_sign` | `w*L1_phase` | `w*S_min` | `w*L2_ampCS` | `w*L2_maxT` | `w*L3_curr` | Weighted Excess | $D_1/U_*$ | $D_2/V_*$ |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1` | `106` | `(1,2)` | `53` | `52` | `26/53` | `3.5386` | `3.7634` | `5.3329` | `7.6228` | `7.6228` | `22.4710` | `163.2085` | **`159.6699`** | `2.83` | `2.57` |
| `2` | `122` | `(1,2)` | `61` | `60` | `30/61` | `2.5762` | `3.8131` | `4.7753` | `6.4849` | `7.6840` | `17.6505` | `104.0261` | **`101.4499`** | `2.61` | `2.26` |
| `3` | `74` | `(1,2)` | `37` | `36` | `18/37` | `4.3798` | `4.8153` | `6.5973` | `7.5810` | `9.8351` | `15.6857` | `103.5735` | **`99.1937`** | `2.48` | `2.67` |
| `4` | `94` | `(1,2)` | `47` | `46` | `23/47` | `0.2707` | `2.8258` | `3.2495` | `4.3790` | `5.6482` | `14.9024` | `72.2630` | **`71.9923`** | `2.00` | `2.42` |
| `5` | `118` | `(1,2)` | `59` | `58` | `29/59` | `3.0945` | `3.3003` | `3.8772` | `4.5391` | `6.8547` | `14.8283` | `72.7552` | **`69.6606`** | `2.00` | `2.45` |
| `6` | `86` | `(1,2)` | `43` | `42` | `21/43` | `1.0914` | `1.7620` | `2.5585` | `3.9151` | `4.4550` | `11.7293` | `45.0233` | **`43.9319`** | `2.30` | `1.67` |
| `7` | `102` | `(1,2)` | `51` | `32` | `16/51` | `1.6043` | `1.6391` | `2.6125` | `3.4293` | `4.8422` | `7.8189` | `41.1667` | **`39.5624`** | `2.12` | `2.48` |
| `8` | `98` | `(1,2)` | `49` | `42` | `3/7` | `3.0937` | `3.2251` | `3.8834` | `4.5904` | `4.8520` | `7.4127` | `41.0825` | **`37.9888`** | `2.40` | `2.31` |
| `9` | `110` | `(1,2)` | `55` | `40` | `4/11` | `2.5190` | `2.6939` | `3.2620` | `3.7762` | `4.8691` | `7.7558` | `38.1480` | **`35.6290`** | `1.80` | `2.73` |
| `10` | `123` | `(1,3)` | `41` | `40` | `80/123` | `2.6500` | `2.8602` | `3.1993` | `3.8275` | `4.0007` | `6.9187` | `37.5776` | **`34.9276`** | `2.42` | `2.24` |

**Top-loss anatomy ($N=512$, rank #1: $q=106$, $(g,h)=(1,2)$, $r=106$, $s=53$, $d=53$, $\#\text{odd}=26$):** $w_q|C|=3.5386$, weighted sign loss `0.2247`, phase loss `1.5696`, paired `ampCS` loss `2.2899`, common-twist sup loss (before weight CS) `12.9293`, weight-CS loss `4.2088`, and residue-imbalance $\ell^1$ loss `140.7375` ($D_1=48.0$ vs $U_*=16.989$, $\mathrm{rms}|x|=10.954$; $D_2=42.0$ vs $V_*=16.338$, $\mathrm{rms}|y|=10.000$).

## 5. Formalized Sharper Inequalities in Lean 4.35.0

Verified in `SharperCrossBounds.lean` and `SharperCrossAudit.lean` importing the untouched upstream `FVLT_COMPOSITE_FAREY_CHARACTER_20261204/ResidueImbalance.lean` module. All inequalities hold unconditionally for arbitrary cutoff $N \in \mathbb{N}$ and arbitrary admissible sector pairs ($g > 0, h > 0, gr = q, hs = q, \gcd(r,s)=d, d \mid r, d \mid s$):

1. **Unit-restricted $\ell^2$ Parseval for odd twists (`odd_twist_energy_eq_residue_l2`):** $\sum_{\psi\text{ odd}} \|T_{Y,r,d}(\psi)\|^2 = \varphi(d)\cdot \mathrm{oddResidueL2}(Y,r,d)$, proved via `twist_eq_unit_residueMass` and `twist_eq_phi_mul_conj_coeff`.
2. **Exact sign and phase loss steps (`odd_cross_abs_le_sum_abs_cross`, `odd_cross_abs_le_sum_amp`):** $|C| \le \sum_{\psi\text{ odd}} |\mathrm{crossEnergy}| \le 2\sum_{\psi\text{ odd}} \|\mathrm{twistAmplitude}_1(\psi)\|\,\|\mathrm{twistAmplitude}_2(\psi)\|$.
3. **Sharper Inequality 1 — Shared-fibre paired energy (`cross_sq_le_shared_fibre_energy`, `sharedSectorEnergy_eq_fibre_conv`, `shared_fibre_bound_le_common_twist`, `shared_fibre_bound_le_imbalance`, `sharedSectorEnergy_le_odd_sector_energy`):** $C^2 \le 4\,\mathrm{sharedSectorEnergy}(\lfloor N/g\rfloor, d\mid r)\,\mathrm{sharedSectorEnergy}(\lfloor N/h\rfloor, d\mid s)$, evaluated character-free via `mulConv`, proved pointwise $\le$ every common-twist bound $(2UV)^2 E(r,d)E(s,d)$ and $\le$ the existing `imbalance` bound `cross_sq_le_imbalance`, and bounded above by the full odd sector diagonal.
4. **Sharper Inequality 2 — Decoupled Dirichlet convolution Parseval (`cross_sq_le_coupled_conv_energy`, `coupledWeightEnergy_eq_conv`, `coupledTwistEnergy_eq_conv`):** $C^2 \le 4\,\mathrm{coupledWeightEnergy}\,\mathrm{coupledTwistEnergy}$, evaluating both $\sum |A(\psi)B(\psi)|^2$ and $\sum |x(\psi)y(\psi)|^2$ character-free via `dirConv`.
5. **Sharper Inequality 3 — Dual $\ell^\infty$-weight $\times$ $\ell^2$-twist bound (`cross_sq_le_weight_sup_l2_twist`):** If $\|A(\psi)B(\psi)\| \le W$ on odd $\psi$, then $C^2 \le 4 W^2 \varphi(d)^2\,\mathrm{oddResidueL2}(Y_1)\,\mathrm{oddResidueL2}(Y_2)$, eliminating all $\ell^1$ residue imbalance dependence.
6. **Combined `min` theorem (`cross_sq_le_min_sharper_bounds`):** $C^2 \le \min(4 E_1 E_2, 4 W_{\mathrm{conv}} T_{\mathrm{conv}}) \le (2 D_1 D_2)^2 E(r,d) E(s,d)$.

### Lean Replay & Axiom Audit (`evidence/REPLAY_SCOUT_LEAN.txt`)

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
mathlib commit: 56a005855ea17e0b0958f73ec801ae140b0a1679
leanchecker PASS upstream/TwistedCount
leanchecker PASS upstream/CompositeTransform
leanchecker PASS upstream/CompositeSectors
leanchecker PASS upstream/CompositeEnergy
leanchecker PASS upstream/CompositeTwists
leanchecker PASS upstream/FareyBlock
leanchecker PASS upstream/ConductorSupport
leanchecker PASS upstream/SectorInterference
leanchecker PASS upstream/CommonLevel
leanchecker PASS upstream/FibreMoment
leanchecker PASS upstream/FibreEnergy
leanchecker PASS upstream/CommonTwistBound
leanchecker PASS upstream/ResidueImbalance
leanchecker PASS SharperCrossBounds
'FareyComposite.twist_eq_unit_residueMass' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.twist_eq_phi_mul_conj_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.odd_twist_energy_eq_residue_l2' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.coefficient_mulConv' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.coefficient_dirConv' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.odd_cross_abs_le_sum_abs_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.odd_cross_abs_le_sum_amp' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.cross_sq_le_shared_fibre_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.sharedSectorEnergy_eq_fibre_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.shared_fibre_bound_le_common_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.shared_fibre_bound_le_imbalance' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.sharedSectorEnergy_le_odd_sector_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.cross_sq_le_coupled_conv_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.coupledWeightEnergy_eq_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.coupledTwistEnergy_eq_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.cross_sq_le_weight_sup_l2_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyComposite.cross_sq_le_min_sharper_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Remaining Analytic Estimate Needed After Summing Over Growing Denominators

The loss audit separates exactly what is missing from a global FAR-25 tail estimate $\sum_{Q(N) < q \le N/4} \frac{\varphi(q)}{q} \sum_{\chi\text{ odd}} |\sum_{g\mid q} A_g(\chi)|^2 = O_\varepsilon(N^{2+\varepsilon})$:

1. **Why the current `imbalance` bound `L3_curr` fails structurally (even under GRH):** Each odd residue twist $T_{Y,r,d}(\psi)$ is bounded by $D(Y,r,d) = \sum_{b \bmod d} |dT(b)| \approx \varphi(d)^{1/2} \|dT\|_2$. For the dominant sector pairs $q = 2d$, $(g,h) = (1,2)$ (where $r = 2d, s = d$ and $d \asymp q/2$), the individual Mertens sums satisfy $\|dT\|_2^2 \lesssim N^{1+\varepsilon} / d$, so under pointwise GRH cancellation $U_* V_* \asymp N / d$ while $D_1 D_2 \asymp \varphi(d) \cdot (N/d) \asymp N$. Since $\sum_{d \le N/8} \sqrt{E(2d,d)E(d,d)}$ scales like $\sum d^{-1}$ to $\log N$, the $\ell^1$ inflation adds a full factor of $\varphi(d) \asymp q$ per pair, explaining the observed $N^{3.12} \to N^{3.17}$ scaling of `L3_curr` across $N = 128 \to 256 \to 512$.
2. **Exact open estimate needed under `L2_ampCS` (`cross_sq_le_shared_fibre_energy`):** Because `sharedSectorEnergy (N/g) dr <= odd_sector_energy N g` (`sharedSectorEnergy_le_odd_sector_energy`), summing `L2_ampCS` across all off-diagonal pairs `(g,h)` at denominator $q$ is bounded unconditionally by $\tau(q) \sum_{g \mid q} E_{\mathrm{diag}}(N, g)$ (with $\tau(q) = O_\varepsilon(N^\varepsilon)$). At $N=512$, `L2_ampCS` drops the cross-term majorant from `1592.60` (`L3_curr`) down to `253.45` (`84.1%` reduction) and `S_min_amp_prod` drops it further to `219.75` (`86.2%` reduction; `N^{2.36}` dyadic step vs `N^{2.41}` for the actual diagonal). To close FAR-25 via `L2_ampCS` or `S3_prodCS`, one still needs an analytic bound over growing denominators $Q(N) < q \le \lfloor N/4 \rfloor$ on the aggregated sector-diagonal sum:
   $$\sum_{Q(N) < q \le \lfloor N/4 \rfloor} \frac{\varphi(q)}{q} \sum_{g \mid q} \mathrm{sharedSectorEnergy}(\lfloor N/g \rfloor, q/g) \ll_\varepsilon N^{2+\varepsilon},$$
   equivalently (via `sharedSectorEnergy_eq_fibre_conv` or Parseval on odd characters):
   $$\sum_{Q(N) < q \le \lfloor N/4 \rfloor} \frac{\varphi(q)}{q} \sum_{g \mid q} \frac{1}{(q/g)^2 \varphi(q/g)^2} \sum_{\psi\text{ odd mod } q/g} \left|\sum_{b \in (\mathbb{Z}/(q/g)\mathbb{Z})^\times} b\,\overline{\psi(b)}\right|^2 \left|\sum_{\substack{1 \le h \le N/g \\ (h, q/g)=1}} M\!\left(\left\lfloor\frac{N}{gh}\right\rfloor\right)\psi(h)\right|^2 \ll_\varepsilon N^{2+\varepsilon}.$$
3. **What remains genuinely open:** Even for the diagonal itself ($g = h = 1$, $r = q$, where $E_{\mathrm{diag}}$ at $N = 128, 256, 512$ grows at `N^{2.12} -> N^{2.41}` on the finite dyadic window), obtaining an $O_\varepsilon(N^{2+\varepsilon})$ upper bound requires nontrivial average cancellation in the weighted twisted Mertens second moments $\sum_{\psi\text{ odd}} \|B_r(\psi)\|^2 |T_{N/g}(\psi)|^2$ (while `coupledTwistEnergy_eq_conv` and `odd_twist_energy_eq_residue_l2` eliminate the $\ell^1$ residue imbalance loss completely on $(\mathbb{Z}/d\mathbb{Z})^\times$). By `cross_sq_le_weight_sup_l2_twist` (`S1_exactW_L2T`), any bound showing $|A(\psi)B(\psi)| \le W(r,s,d)$ coupled with a $q$-averaged $\ell^2$ second-moment bound on `oddResidueL2(N/g, r, d)` avoids character-by-character GRH completely — but establishing $\sum_{q \le N/4} \cdots \ll_\varepsilon N^{2+\varepsilon}$ remains an open analytic problem.

## 7. Verified File & SHA-256 Manifest

### Pinned Upstream Inputs (`FVLT_COMPOSITE_FAREY_CHARACTER_20261204` & `TwistedCount.lean`)

| File | Bytes | SHA-256 |
|---|---:|---|
| `check_common_level.py` | `5189` | `03469f12e0c3afdae3c5805f07ddb551b0159af26da5ba29e9bd4a811e7a2580` |
| `check_interference.py` | `2253` | `3a2d4a9d9617c42c5463604899881d8bc7ceca4ba59901a43a03db3672e2afc7` |
| `CommonLevel.lean` | `4479` | `460c50f72418effe15b565fbbe445129599531f94e4e455850e5f4763a42bced` |
| `CommonTwistBound.lean` | `2712` | `5c9c2b3a79e5f4206b0dd94d761255891a6042cbc91b74004a72a075e00e060d` |
| `ResidueImbalance.lean` | `3130` | `98d68e58e3df3c394b8fe22d58b5a66eac2ec3dfc7710956d211450e4d5767e3` |
| `FibreEnergy.lean` | `3453` | `4a68dd554f56087c8c06a648a050c83e64b935738da207333161e58752c2b651` |
| `FibreMoment.lean` | `3146` | `8606a007a201d7a1043bc91dba990bd3c18f70bc4bab88ed7a8bcef90f3ddd33` |
| `Level21.lean` | `658` | `2d19d8501d7ad2d84b107d8790eb7405e3a7b4a16c7a8106a7fd9f7ec835cbbb` |
| `SectorInterference.lean` | `4930` | `deaadaf8141b118db602e9dd53b56456fa4a9e3469db882bc179c4f1cece328c` |
| `ConductorSupport.lean` | `3683` | `c49389a7494bba73176a8332d4fc223a1ff73e1852516450382605ba8f8dabad` |
| `FareyBlock.lean` | `875` | `e3349e713f442d50898e700ae0fc1cba4930a33ecad0f74425d864d2179018f9` |
| `CompositeTwists.lean` | `2851` | `9328669388dc75740b923a0f9ea1cc245581962db07d16d75c1b3f8a6b1228f8` |
| `CompositeEnergy.lean` | `6410` | `4c572d099735fb3f30ce5664dbae7556016e56552c7efcfefecedc437fc5e680` |
| `CompositeSectors.lean` | `5360` | `1088d34e2c6784673a2c9b404e627e9159739ce5404fad78d99641a80b7a53a8` |
| `CompositeTransform.lean` | `6116` | `21070618b634f6dfab1f7332c9bb0b71460a81784a6dabcaf83b46ab5eed24ee` |
| `TwistedCount.lean` | `8205` | `25b6b49f5b1e14a170dfcae5d6c82fc98a6cc746bdb6fbc745dc7fa4fd2aeb60` |

### Additive Deliverables (`FVLT_COMPOSITE_FAREY_LOSS_AUDIT_v0_1_20261204`)

| File | Bytes | SHA-256 |
|---|---:|---|
| `audit_loss_blocks.py` | `32767` | `95f8df9acb7823e96e53f47c0a605f49feadd6de8a111b6745fd66ddde0d941c` |
| `SharperCrossBounds.lean` | `35906` | `e60cd5a39e9139eef088d06d16bc652b8ee8c880112874745062e036e67ac0db` |
| `SharperCrossAudit.lean` | `1023` | `af0cac98b2d9936641558e1c6c8d33d82b1e53b8edb80172dbeef523aca7c077` |
| `compile_and_check_scout.sh` | `1813` | `04f3e5b8a078750e0fac42cdb28718b9231e353a819aa02fe380b5571627012a` |
| `build_report_and_manifest.py` | `28663` | `1660c7da8c8910ae0c60c449bdcf5306ed9518a664d36925028d382bbe5877b6` |
| `evidence/loss_audit_blocks.json` | `126877` | `41f61a887bb4b2487c6fabad194a849ff5ddd0befcf6b6f905b0c1f5697178bc` |
| `evidence/ranked_pairs_all_blocks.csv` | `285352` | `ece036c5501185c94a9fa2536c5d2a2d9cf4470b3be957cbef35fdbcbac4d15b` |
| `evidence/REPLAY_SCOUT_LEAN.txt` | `4180` | `bfc5909681af57ac81b40de067f319ccef7af4cc8112b1441022fa617368c4ec` |
| `README.md` | `1810` | `c12dcaf0bc2a5bb535257668b7b58bbd98ee23659b815b0128068a9c5cc2f77b` |
| `REPORT.md`, `SHA256SUMS.txt` | — | Self-referential manifests verified in [SHA256SUMS.txt](SHA256SUMS.txt) |
