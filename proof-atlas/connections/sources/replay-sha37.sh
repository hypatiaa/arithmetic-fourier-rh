#!/usr/bin/env bash
set -euo pipefail
project="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=3
(cd "$project" && lake build OAI.NumberTheory.ShaFiniteness.Comparator && lake env leanchecker -v OAI.NumberTheory.ShaFiniteness.Comparator)
export LEAN_PATH="$PWD:$(cd "$project" && lake env printenv LEAN_PATH)"
lean --version | grep '4.34.1'
test -f ArithmeticFactors37.olean
for m in Kummer37 Descent37 Sha37 ShaDescent37; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean --trust=0 -DwarningAsError=true -DautoImplicit=false ShaAudit37.lean
