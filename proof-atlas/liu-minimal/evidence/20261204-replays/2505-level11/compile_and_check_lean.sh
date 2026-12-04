#!/usr/bin/env bash
set -euo pipefail

cd /home/saphir/liu_level11_petersson_virasoro_20261204/lean_replay

LP="/home/saphir/liu_level11_petersson_virasoro_20261204/lean_replay"
for d in /home/saphir/mlc_lean_v0_1/.lake/packages/*/.lake/build/lib/lean /home/saphir/mlc_lean_v0_1/.lake/build/lib/lean; do
  if [ -d "$d" ]; then
    LP="${LP}:${d}"
  fi
done
export LEAN_PATH="$LP"

LEAN="/home/saphir/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
LEANCHECKER="/home/saphir/.elan/bin/leanchecker"

echo "=== Host & Lean version ==="
hostname
"$LEAN" --version

echo "=== SHA256 inputs ==="
sha256sum VirasoroOccupation.lean VirasoroEnergyRecurrence.lean VirasoroHilbertDomain.lean DirectedLadder.lean LiuFirstArrowPairing.lean AxiomAudit.lean

for mod in VirasoroOccupation VirasoroEnergyRecurrence VirasoroHilbertDomain DirectedLadder LiuFirstArrowPairing; do
  echo "=== Compile ${mod}.lean ==="
  "$LEAN" -DwarningAsError=true -o "${mod}.olean" "${mod}.lean"
done

echo "=== AxiomAudit.lean ==="
"$LEAN" -DwarningAsError=true -o AxiomAudit.olean AxiomAudit.lean

echo "=== leanchecker replay ==="
for mod in VirasoroOccupation VirasoroEnergyRecurrence VirasoroHilbertDomain DirectedLadder LiuFirstArrowPairing; do
  "$LEANCHECKER" "$mod" && echo "leanchecker PASS $mod"
done
