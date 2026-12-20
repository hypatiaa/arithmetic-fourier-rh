#!/usr/bin/env bash
set -euo pipefail
project="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=3
export LEAN_PATH="$PWD:$(cd "$project" && lake env printenv LEAN_PATH)"
lean --version | grep '4.34.1'
test -f ShaDescent37.olean
test -f RealCover37.olean
for m in Principal37 CubicField37 DiscField37 GlobalUnits37 GlobalUnits37Apply GlobalUnits37Even KummerLift37 KummerLift37Quot KummerLift37Rat KummerLift37Data LocalDescent37 LocalValuation37 LocalBranch37 EvenPlaces37 RealPlaces37 LocalToTwo37; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean --trust=0 -DwarningAsError=true -DautoImplicit=false NextAudit37.lean
