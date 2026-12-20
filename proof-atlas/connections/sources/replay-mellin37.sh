#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
project="$(cd "$1" && pwd)"
export LEAN_NUM_THREADS=3
export LEAN_PATH="$PWD:$(cd "$project" && lake env printenv LEAN_PATH)"
lean --version | grep '4.34.1'
test -f Reduction37.olean
for m in Central37 LogKernel37 Split37 Sign37 Moments37 MellinDerivative37 Level37 Cusp37 Identification37 Model37 Fibres37 PointCount37 VerifiedMellin37; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean --trust=0 -DwarningAsError=true -DautoImplicit=false MellinAudit37.lean
