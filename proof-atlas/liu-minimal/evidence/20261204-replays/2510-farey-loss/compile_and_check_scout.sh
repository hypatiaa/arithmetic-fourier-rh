#!/usr/bin/env bash
set -euo pipefail

cd /home/saphir/fvlt_composite_farey_loss_audit_v0_1_20261204

export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$HOME/.elan/bin:$PATH"
packages="/home/saphir/mlc_lean_v0_1/.lake/packages"
if [ ! -d "$packages/mathlib" ]; then
  packages="$HOME/rule30_theorem_library/v36/.lake/packages"
fi

echo "=== Lean version ==="
lean --version
echo "=== Mathlib commit ==="
git -C "$packages/mathlib" rev-parse HEAD
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = "56a005855ea17e0b0958f73ec801ae140b0a1679"

export LEAN_PATH="$PWD/upstream:$PWD"
for path in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$path" ]; then
    LEAN_PATH="$LEAN_PATH:$path"
  fi
done

upstream_mods=(
  TwistedCount
  CompositeTransform
  CompositeSectors
  CompositeEnergy
  CompositeTwists
  FareyBlock
  ConductorSupport
  SectorInterference
  CommonLevel
  FibreMoment
  FibreEnergy
  CommonTwistBound
  ResidueImbalance
)

echo "=== SHA256 pinned upstream Lean inputs ==="
(
  cd upstream
  for m in "${upstream_mods[@]}"; do
    sha256sum "$m.lean"
  done
)

echo "=== Compile & leanchecker upstream chain ==="
(
  cd upstream
  for m in "${upstream_mods[@]}"; do
    lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker "$m"
    echo "leanchecker PASS upstream/$m"
  done
)

echo "=== SHA256 additive deliverable Lean files ==="
sha256sum SharperCrossBounds.lean SharperCrossAudit.lean

echo "=== Compile SharperCrossBounds.lean ==="
lean -j2 -DwarningAsError=true -o SharperCrossBounds.olean SharperCrossBounds.lean

echo "=== leanchecker replay SharperCrossBounds ==="
leanchecker SharperCrossBounds
echo "leanchecker PASS SharperCrossBounds"

echo "=== Axiom audit (SharperCrossAudit.lean) ==="
lean -j2 -DwarningAsError=true SharperCrossAudit.lean
