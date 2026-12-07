#!/usr/bin/env bash
set -euo pipefail

# Run from the repository root with the pinned Lean toolchain and Mathlib.
dir=Lean/projects/square-root-cancellation/averaged-mobius
lake env lean --version
printf 'Mathlib %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
lake build WOA2
lake env lean -DwarningAsError=true "$dir/AxiomAuditWOA2.lean"

for module in SquarefreeBlockCounts FloorIdentityWitness CenteredColumnLowerBound \
    FareyAnchorMass FareyEnergyAssembly FareyGramObstruction AxiomAuditWOA2; do
  lake env leanchecker "$module"
  printf 'leanchecker PASS %s\n' "$module"
done
