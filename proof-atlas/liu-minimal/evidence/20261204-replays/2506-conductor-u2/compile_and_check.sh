#!/usr/bin/env bash
set -euo pipefail

cd /home/saphir/liu_conductor_u2_doubling_20261204

LP="/home/saphir/liu_conductor_u2_doubling_20261204"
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
sha256sum LiuConductorAndU2Doubling.lean

echo "=== Compile LiuConductorAndU2Doubling.lean ==="
"$LEAN" -DwarningAsError=true -o LiuConductorAndU2Doubling.olean LiuConductorAndU2Doubling.lean

echo "=== leanchecker replay ==="
"$LEANCHECKER" LiuConductorAndU2Doubling && echo "leanchecker PASS LiuConductorAndU2Doubling"
