# Independent Scout Verification: Tooling `v0.15.0`, Virasoro/Directed-Ladder Lean Replay, Level-11 $B_{11,\infty}$ Brandt Petersson Model, & Split Verification

Prepared for `saphir` (Vision seat). All hashes, byte counts, Lean outputs, and computational tables below are script-generated directly from verified files on disk.

## 1. Tooling Status (`fvlt-fourier v0.15.0` on Neo & Scout)

- **Neo MCP Server:** `c:\Users\robin\s6_atom\FVLT_HILBERT_READOUT_SKILL_20261204\tools\fvlt-fourier\mcp_server.py` (LF SHA-256 `561e86448ee52055e9a099561ca3672f268e156a732b44280096474af6a6f965`), version `0.15.0`, **26 tools**, `probe.py` result `{"version": "0.15.0", "modules": 26, "virasoro_modes": 7, "bin_7": 14}`.
- **Scout MCP Server:** `/home/saphir/fvlt_fourier_mcp_v0_15_0_20261204` (`mcp_server.py` CRLF-zip SHA-256 `f8c8e77ce908f261b24c31f5a8374a5b69b2d7f5344ca83e5f5a4b60a8b89fdd`), version `0.15.0`, **26 tools**, launcher `~/.local/bin/fvlt-fourier-mcp` `bin_7=14`.
- **Antigravity Session Cache Note:** Current active conversation schema cache holds `23` schemas; the `3` newly added tools not yet in the pre-loaded schema cache are `IndexCalculus, RandomPick, VirasoroReadout`. Note `mcp_config.json` `cwd` still points to `fvlt_fourier_mcp_v0_11_0_20261203` while `args[1]` already runs the `0.15.0` server script (`c:\Users\robin\s6_atom\FVLT_HILBERT_READOUT_SKILL_20261204\tools\fvlt-fourier\mcp_server.py`).

## 2. Independent Scout Lean 4.35.0 & `leanchecker` Replay (Item 2)

- **Compiler:** `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` (`-DwarningAsError=true` on Scout, zero warnings, zero `sorry`, zero errors).
- **Independent Kernel Replay (`leanchecker`):** `5/5` modules PASS (`VirasoroOccupation, VirasoroEnergyRecurrence, VirasoroHilbertDomain, DirectedLadder, LiuFirstArrowPairing`).
- **Audited Declarations (`AxiomAudit.lean`):** `33` declarations across all 5 modules checked; all depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.

| File (on Scout LF) | SHA-256 on Scout |
|---|---|
| `VirasoroOccupation.lean` | `3afc004e879ac31e9f143e26822669a61898aeeaf31d06c00cff8626296c5b14` |
| `VirasoroEnergyRecurrence.lean` | `cf845bb8ee6c753cecd11e10c9828c619202bbd96112b9d6848d7437d0edb615` |
| `VirasoroHilbertDomain.lean` | `779448fd144c0790cbc1159ac7701dcc33ff580143174db7458f393ee21a204c` |
| `DirectedLadder.lean` | `c682ad4dc586de359da44e76e04be918bf9eb3460817c68ce0e43543b02af963` |
| `LiuFirstArrowPairing.lean` | `a18f9928fe396d232f73adf949fc6726eccea567a3eb5da24972d8609fd7adde` |
| `AxiomAudit.lean` | `bd12eea3f89e4d7b8e504921634eb2edb939692b0a1ca798080e9f5fc5fcf393` |

## 3. Exact Level-11 Cusp Form $f_{11}$ & $B_{11,\infty}$ Brandt Petersson Model (Item 3)

- **Suite 1 ($f_{11} = \eta(z)^2\eta(11z)^2$, $n \le 150$):** `577` coprime pairs checked (`0` failures), `5` prime-square checks (`0` failures), `35` primes satisfy $|a_p| \le 2\sqrt{p}$ (`all_ok=True`). First eigenvalues $a_p$: `p=2:-2, 3:-1, 5:1, 7:-2, 11:1, 13:4`.
- **Suite 2 ($B_{11,\infty} = (-1,-11/\mathbb{Q})$ Exact Brandt Lattice Enumeration):**
  - Maximal orders $\mathcal{O}_1, \mathcal{O}_2$ (`disc_O1=121`), stabilizer half-unit orders `w1=2, w2=3`, Eichler mass `1/w1 + 1/w2 = 5/6` (matches `(11-1)/12 = 5/6`).
  - Exact rational Petersson metric: `W_pet = diag(1/2, 1/3)` (`petersson_sym_all_1_to_30=True`).
  - Eisenstein eigenvector `[1, 1]` (`norm_sq=5/6`, `ok=True`); orthogonal cuspidal eigenvector `[2, -3]` (`norm_sq=5`) matches **$a_n(f_{11})$ for every $1 \le n \le 30$** (`ok=True`).
  - Sample Brandt matrices: `B(2)=[[1, 2], [3, 0]]`, `B(3)=[[2, 2], [3, 1]]`, `B(11)=[[1, 0], [0, 1]]`.

### Non-Circular Feed into `fvlt-fourier v0.15.0` `Prop5_2TupleInspector` (`liu_first_arrow`)

- **Scope & Standing:** Concrete **finite-dimensional level-11 Jacquet–Langlands Brandt-module Petersson toy realization**. Does **not** evaluate Liu's global infinite-dimensional $U(m,m)$ / $U(n)$ first-arrow Petersson inner products (`actual_first_arrow: "open"`). No matrix was ever defined by inverting the Gram identity: $A$, $B = A^* A$, and $V$ were constructed independently in $W_{\text{pet}}$-coordinates from $B(2)$.
- **2D Brandt Perturbation Test (`A = I + (1/20) B(2)`, `||V - I||_Pet = 129/400` <= 1/2, `16` ordered basis/eigen pairs):** `weighted_gram=equal_on_supplied_pairs`, `adjoint_return=equal_on_supplied_pairs`, `scaled_return=equal_on_supplied_pairs`.
- **1D $f_{11}$ Cuspidal Subspace Test (`A = B(2) + 5I`, `<v_cusp, v_cusp>_Pet = 5`, `w0=2, B_xi=3, C=54`):** `weighted_gram=equal_on_supplied_pairs`, `adjoint_return=equal_on_supplied_pairs`, `scaled_return=equal_on_supplied_pairs`.
- **Negative Control (unweighted metric $I_2$ omitting $w_1=2, w_2=3$):** `weighted_gram=unequal_on_supplied_pair` (`first_difference: {'x': 'e1', 'y': 'e1', 'lhs': ['27/4', '0'], 'rhs': ['1341/200', '0']}`).

## 4. Independent Directed-Ladder Split & `VirasoroReadout` Verification (Suite 4)

- **`fvlt-fourier v0.15.0` `VirasoroReadout` on Scout:** `first_modes` `bin_7=14`, `hilbert_example` `input_tail_norm_squared=1/16384`, `directed_ladder(cutoff=21, shortcut=1)` `old_q_T_squared_X2=3/64`.
- **Independent Matrix Verification across $K \in \{9, 21, 45, 99, 123, 128\}$:**

| Cutoff $K$ | Localized `||G||_2` | Localized `||G-C||_2` (`< 8/19`) | Far-end `|T^2_{K-2,K} - T^2_{K,K-2}|` | Repeated-ladder Commutator Lower Bound (`> 3/32 = 0.09375`) |
|---:|---:|---:|---:|---:|
| 9 | 0.78699937 | 0.23970855 | 0.00e+00 | 0.20367855 |
| 21 | 0.78699937 | 0.23970856 | 0.00e+00 | 0.17808580 |
| 45 | 0.78699937 | 0.23970856 | 0.00e+00 | 0.16898971 |
| 99 | 0.78699937 | 0.23970856 | 0.00e+00 | 0.16523064 |
| 123 | 0.78699937 | 0.23970856 | 0.00e+00 | 0.16467237 |
| 128 | 0.78699937 | 0.23970856 | 0.00e+00 | 0.16456877 |

## 5. Package Artifact Checksums

| File | Bytes | SHA-256 |
|---|---:|---|
| `check_tools.py` | 5525 | `3ba71edeb4ab231650c58ce1273f8543f66168e05cd38145475da3ee2d9b12df` |
| `compile_and_check_lean.sh` | 1285 | `f610c3149e0f07b60b659a38464580947b843ea6dba48b51dd592bd948ef01f6` |
| `AxiomAudit.lean` | 2044 | `bd12eea3f89e4d7b8e504921634eb2edb939692b0a1ca798080e9f5fc5fcf393` |
| `scout_level11_petersson_virasoro.py` | 35133 | `347ed179f9f22bcee73f2726b79b19da46fc8ed518bb3ac79c4783f34abc535d` |
| `build_and_verify_package.py` | 14241 | `75cb38d1ebaf97bd3dbd9b87c12b26820aae45d331e2d89bf6b8ba16aff66c9a` |
| `evidence/scout_tool_check.json` | 4718 | `f6530a61ebdfb8832a84cef91be57c3fc273d26bad19b2d651e783fc7118e99b` |
| `evidence/REPLAY_SCOUT_LEAN.txt` | 5850 | `304d73644b73b1843580b2ae30f9435c6c2b58b441127e819b1e313816b4a216` |
| `evidence/scout_level11_petersson_virasoro.json` | 15492 | `9bbfde9fcee89e19ded5e1c61ac20d65222b69567ff065182ee72f78fdff3b90` |
