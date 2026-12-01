# Finite bounds for the Möbius band and its common shell interior

For a natural cutoff $X$, let $V(X)=\sum_{\substack{X/2<n\le X\\(n,6)=1}}\mu(n)$, with a strict lower endpoint. Lean proves the exact restoration $M(X)=V(X)-V(\lfloor X/3\rfloor)$, where $M(X)=\sum_{1\le n\le X}\mu(n)$. The kernel evaluates all 32 positive cutoffs below 33 and proves $|V(X)|\le\sqrt X$ for $0\le X\le32$. [Restoration](FiniteHurstTransfer.lean#L23) · [Exact values](FiniteHurstTransfer.lean#L37) · [Small-cutoff bound](FiniteHurstTransfer.lean#L44)

## Bounds from the finite Mertens computation

The named hypothesis `HurstFiniteMertens` states $|M(X)|\le(571/1000)\sqrt X$ for natural $33\le X\le10^{16}$. Hurst reports the computation in §6.1. Johnston, Leong, and Tudzi state the exact bound in Proposition A.3, equation (A.10). The kernel verifies the deductions from this input. [Lean hypothesis](FiniteHurstTransfer.lean#L17) · [Hurst, §6.1](https://arxiv.org/pdf/1610.08551#page=8) · [Proposition A.3](https://arxiv.org/pdf/2408.04143#page=28)

- **Dyadic band.** For $X\le10^{16}$, $|V(X)|\le(1352/1000)\sqrt X$. Strong induction uses the restoration identity and the rational inequality $\sqrt{\lfloor X/3\rfloor}\le(231/400)\sqrt X$. [Lean theorem](FiniteHurstTransfer.lean#L63)
- **Common shell interior.** For $B\le 10^8$, set $H=B^2$ and $L=\lfloor((B+1)^2-1)/2\rfloor$. The signed sum on $L<n\le H$ with $(n,6)=1$ has absolute value at most $(2352/1000)B$. The lower endpoint shift removes at most $B$ terms of absolute weight at most one from the band at $H$. [Strip comparison](FiniteHurstTransfer.lean#L101) · [Lean theorem](FiniteHurstTransfer.lean#L124)

These transfers have finite ranges. The uniform estimates over arbitrary cutoffs and shells remain open in this approach.

## Replay

The six public declarations passed kernel replay on Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The receipt records the exact source hashes and the axiom audit. [Replay receipt](FINITE_HURST_TRANSFER_REPLAY.txt)

The development imports the existing dyadic band and common-interior definitions. Both dependencies can be downloaded at the checked source pins. [PrimeSwitch.lean](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/f15717af48d2c600adfe26ac08a50b0b22d46504/proof-atlas/evidence/prime-switch/PrimeSwitch.lean) · [QuotientInterior.lean](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/31bfdbcdce46e9c3d402a3b38a1beaf0ed490311/proof-atlas/square-root-cancellation/quotient-walk/QuotientInterior.lean)

To rerun, use `lake exe cache get` from the repository root to prepare the pinned Mathlib cache. Place the three Lean files and the pinned replay script together in a nested temporary directory such as `work/replay/inputs`. Set `MATHLIB_PACKAGES` to the absolute path of the repository’s `.lake/packages` directory. Set `LEAN_BINDIR` if Lean 4.35.0 is installed outside elan’s default location. From the directory containing the copied files, run the following command. [Replay script](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/31bfdbcdce46e9c3d402a3b38a1beaf0ed490311/proof-atlas/square-root-cancellation/quotient-walk/replay.py)

```sh
python replay.py PrimeSwitch QuotientInterior FiniteHurstTransfer
```
