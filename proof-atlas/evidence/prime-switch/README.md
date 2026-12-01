# Prime switches, equal-probe teeth, and endpoint packing

The December 1, 2026 report follows Robin Miller’s factorial oracle into the prime-to-six dyadic Möbius band. Lean checks the prime switch, the ordered teeth, equal-probe cancellation, the singleton prime fibres, and the endpoint count. The signed sum beyond the endpoint contribution remains open. [Report](REPORT.md)

- [Band replay](REPLAY.txt) covers `PrimeSwitch`, `SwitchGrowth`, `RatioPair`, `LargePairBoundary`, `DiamondWindow`, and `ClippedEdge`.
- [Oracle replay](ORACLE_REPLAY.txt) covers `FactorSearch`, `FourierHelix`, `OracleAtoms`, `SpinReadout`, and `GearboxPair`.
- [Prime-fibre replay](PRIME_ORDER_REPLAY.txt) covers `FactorSearch`, `OracleAtoms`, and `PrimeOrder`.

The receipts record Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. All checked Lean files retain their original bytes, including the sources in `upstream/` needed by the replay. Compare the [file manifest](SHA256SUMS.txt) with the `Compiling` hashes in the receipts. The public edition of the report adjusts the references that led to workspace files, and the replay harness looks for its sources and package cache relative to this folder.

Run `python replay.py` with a Lean 4.35.0 installation and a built cache of the pinned Mathlib package and its dependencies. Set `MATHLIB_PACKAGES` to the directory containing `mathlib` and the other Lake packages if the cache is outside `.lake/packages`. Set `LEAN_BINDIR` if the pinned Lean installation is outside the default elan toolchain directory. The harness compiles the listed modules, checks their theorem axioms, and replays them from imports.

Run `python large_atom_pairs.py` with NumPy for the exact integer band checks or `python phase_returns.py` for the rational bounds on the Mellin near-returns.

The [square-shell and gearbox audit](BRIDGE_AUDIT.md) records a separate written reduction. Its exact checker gives a common-interior contribution of −2,673 on the shell containing the peak. The uniform interior estimate remains open. [Checker](check.py)
