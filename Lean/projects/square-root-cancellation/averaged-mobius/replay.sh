#!/usr/bin/env bash
set -euo pipefail

# Run from the repository root with the Lean toolchain and manifest in this checkout.
dir=Lean/projects/square-root-cancellation/averaged-mobius
lake env lean --version
printf 'Mathlib %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
lake build WOA1

lake env lean -DwarningAsError=true "$dir/AxiomAuditWOA1.lean"

for module in QuotientInterior SmallDivisorProduct CrystalBridge Verified \
    Period6Primitive AveragedBandDefinitions QuotientStrictCutoff BandCutoff \
    SingleAverageDecomposition IteratedAverageReduction MellinLandauClosure \
    WOA1 AxiomAuditWOA1; do
  lake env leanchecker "$module"
  printf 'leanchecker PASS %s\n' "$module"
done
