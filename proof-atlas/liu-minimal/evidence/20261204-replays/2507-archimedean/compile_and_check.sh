#!/usr/bin/env bash
set -euo pipefail

cd /home/saphir/liu_archimedean_bargmann_jacobi_20261204

LP="/home/saphir/liu_archimedean_bargmann_jacobi_20261204"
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
sha256sum LiuArchimedeanBargmannJacobi.lean

echo "=== Compile LiuArchimedeanBargmannJacobi.lean ==="
"$LEAN" -DwarningAsError=true -o LiuArchimedeanBargmannJacobi.olean LiuArchimedeanBargmannJacobi.lean

echo "=== leanchecker replay ==="
"$LEANCHECKER" LiuArchimedeanBargmannJacobi && echo "leanchecker PASS LiuArchimedeanBargmannJacobi"
