#!/usr/bin/env bash
set -euo pipefail
project="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=3
export LEAN_PATH="$PWD:$(cd "$project" && lake env printenv LEAN_PATH)"
lean --version | grep '4.34.1'
test -f ShaDescent37.olean
for m in HalfWindow37 HalfComparison37 DoubleClass37 OddClass37 Parity37 UnitFilter37 Cover37 RealCover37; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean --trust=0 -DwarningAsError=true -DautoImplicit=false TwoAudit37.lean
