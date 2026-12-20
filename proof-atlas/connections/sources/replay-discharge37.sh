#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Supply the pinned built Lean project. The previous full source bundle
# should already have been replayed in this directory, through Orbit37.
project="$(cd "$1" && pwd)"
export LEAN_NUM_THREADS=3
export LEAN_PATH="$PWD:$(cd "$project" && lake env printenv LEAN_PATH)"
lean --version | grep '4.34.1'
test -f Orbit37.olean
for m in Canonical37 Coordinates37 Global37 Box37 Multiples37 Primitive37 Generator37 Integral37 Enclose37 Mellin37 Period37 Coefficients37 Reduction37; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean --trust=0 -DwarningAsError=true -DautoImplicit=false AuditDischarge37.lean
