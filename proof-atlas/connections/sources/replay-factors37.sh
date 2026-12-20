#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
project="$(cd "$1" && pwd)"
export LEAN_NUM_THREADS=3
export LEAN_PATH="$PWD:$(cd "$project" && lake env printenv LEAN_PATH)"
lean --version | grep '4.34.1'
test -f VerifiedMellin37.olean
for m in Smooth37 Index37 Projective37 Gauss37 Landen37 AgmLimit37 Differential37 Components37 Neron37 ArithmeticFactors37; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean --trust=0 -DwarningAsError=true -DautoImplicit=false FactorAudit37.lean
