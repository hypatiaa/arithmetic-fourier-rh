#!/usr/bin/env bash
set -euo pipefail

cd /home/saphir/fvlt_sol_four_deliverables_20261204

LP="/home/saphir/fvlt_sol_four_deliverables_20261204:/home/saphir/liu_first_arrow_gram_closure_20261204"
for d in /home/saphir/mlc_lean_v0_1/.lake/packages/*/.lake/build/lib/lean /home/saphir/mlc_lean_v0_1/.lake/build/lib/lean; do
  if [ -d "$d" ]; then
    LP="${LP}:${d}"
  fi
done
export LEAN_PATH="$LP"

LEAN="/home/saphir/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
LEANCHECKER="/home/saphir/.elan/bin/leanchecker"

echo "=== Lean version ==="
"$LEAN" --version

echo "=== SHA256 inputs ==="
sha256sum DivisorHelixFactorization.lean SuperclassConductorBridge.lean CompositeFareyCharacterEnergy.lean LiuConcreteU2FirstArrowInstance.lean AxiomAudit.lean

echo "=== Compile DivisorHelixFactorization.lean ==="
"$LEAN" -DwarningAsError=true -o DivisorHelixFactorization.olean DivisorHelixFactorization.lean

echo "=== Compile SuperclassConductorBridge.lean ==="
"$LEAN" -DwarningAsError=true -o SuperclassConductorBridge.olean SuperclassConductorBridge.lean

echo "=== Compile CompositeFareyCharacterEnergy.lean ==="
"$LEAN" -DwarningAsError=true -o CompositeFareyCharacterEnergy.olean CompositeFareyCharacterEnergy.lean

echo "=== Compile LiuConcreteU2FirstArrowInstance.lean ==="
"$LEAN" -DwarningAsError=true -o LiuConcreteU2FirstArrowInstance.olean LiuConcreteU2FirstArrowInstance.lean

echo "=== Axiom audit ==="
"$LEAN" -DwarningAsError=true AxiomAudit.lean

echo "=== leanchecker replay ==="
"$LEANCHECKER" DivisorHelixFactorization && echo "leanchecker PASS DivisorHelixFactorization"
"$LEANCHECKER" SuperclassConductorBridge && echo "leanchecker PASS SuperclassConductorBridge"
"$LEANCHECKER" CompositeFareyCharacterEnergy && echo "leanchecker PASS CompositeFareyCharacterEnergy"
"$LEANCHECKER" LiuConcreteU2FirstArrowInstance && echo "leanchecker PASS LiuConcreteU2FirstArrowInstance"
