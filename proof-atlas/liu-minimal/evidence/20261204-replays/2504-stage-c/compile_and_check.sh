#!/usr/bin/env bash
set -euo pipefail

cd /home/saphir/liu_siegel_schur_stagec_20261204

LP="/home/saphir/liu_siegel_schur_stagec_20261204"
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
sha256sum LiuFirstArrowWordBound.lean LiuLatticeReconstruction.lean LiuFirstArrowGramClosure.lean LiuSiegelWeilSchurStageC.lean

echo "=== Compile LiuFirstArrowWordBound.lean ==="
"$LEAN" -DwarningAsError=true -o LiuFirstArrowWordBound.olean LiuFirstArrowWordBound.lean

echo "=== Compile LiuLatticeReconstruction.lean ==="
"$LEAN" -DwarningAsError=true -o LiuLatticeReconstruction.olean LiuLatticeReconstruction.lean

echo "=== Compile LiuFirstArrowGramClosure.lean ==="
"$LEAN" -DwarningAsError=true -o LiuFirstArrowGramClosure.olean LiuFirstArrowGramClosure.lean

echo "=== Compile LiuSiegelWeilSchurStageC.lean ==="
"$LEAN" -DwarningAsError=true -o LiuSiegelWeilSchurStageC.olean LiuSiegelWeilSchurStageC.lean

echo "=== leanchecker replay ==="
"$LEANCHECKER" LiuFirstArrowWordBound && echo "leanchecker PASS LiuFirstArrowWordBound"
"$LEANCHECKER" LiuLatticeReconstruction && echo "leanchecker PASS LiuLatticeReconstruction"
"$LEANCHECKER" LiuFirstArrowGramClosure && echo "leanchecker PASS LiuFirstArrowGramClosure"
"$LEANCHECKER" LiuSiegelWeilSchurStageC && echo "leanchecker PASS LiuSiegelWeilSchurStageC"
