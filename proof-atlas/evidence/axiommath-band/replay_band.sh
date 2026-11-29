#!/usr/bin/env bash
# Usage: bash replay_band.sh UPSTREAM_CHECKOUT FVLT_CHECKOUT NEW_WORK_DIR [--joint]
# UPSTREAM_CHECKOUT must have its pinned Lake dependencies and a Mathlib cache.
# --joint additionally requires the compiled +New.Reduction.OneSidedBound:olean.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
upstream=$(cd "${1:?AxiomMath checkout}" && pwd)
fvlt=$(cd "${2:?FVLT checkout}" && pwd)
work=${3:?fresh output directory}
mode=${4:-}
[[ -z "$mode" || "$mode" == --joint ]] || exit 2
[[ ! -e "$work" ]] || { echo 'Use a fresh output directory.' >&2; exit 2; }
up_pin=c578e9b1b80b7d649bde82eb8f0ff02d176ae301
fvlt_pin=8370e7a4e1fb87caf50404b767b7d9af6c3eec19
[[ $(git -C "$upstream" rev-parse HEAD) == "$up_pin" ]]
[[ $(git -C "$upstream/.lake/packages/mathlib" rev-parse HEAD) == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
[[ $(git -C "$upstream/.lake/packages/dedekind_zeta" rev-parse HEAD) == 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4 ]]
mkdir -p "$work/original"
cd "$work"
work=$PWD
exec > >(tee build.log) 2>&1
bin=$(cd "$upstream" && lake env lean --print-prefix)/bin
export PATH="$bin:$PATH"
project_path=$(cd "$upstream" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$project_path"
[[ $(lean --version) == *'version 4.36.0,'* ]]
lean --version
git -C "$upstream" show "$up_pin:lean/Statements.lean" > Statements.lean
for module in CrystalBridge CrystalBridgeConverseC1 CrystalBridgeConverseC2 CrystalBridgeConverseC3 CrystalBridgeConverseC4 CrystalBridgeConverse; do
  git -C "$fvlt" show "$fvlt_pin:Lean/projects/farey-character-bridge/$module.lean" > "original/$module.lean"
done
git -C "$fvlt" show "$fvlt_pin:Lean/projects/arithmetic-fourier-rh/Verified.lean" > original/Verified.lean
python3 "$here/prepare_perron.py" original/Verified.lean original/CrystalBridgeConverseC4.lean .
cp original/{CrystalBridge,CrystalBridgeConverseC1,CrystalBridgeConverseC2,CrystalBridgeConverseC3,CrystalBridgeConverse}.lean .
cp "$here"/{RationalPredicate,RationalBandTransfer}.lean .
modules=(Statements CrystalBridge RationalPredicate CrystalBridgeConverseC1 CrystalBridgeConverseC2 CrystalBridgeConverseC3 PerronForC4 CrystalBridgeConverseC4 CrystalBridgeConverse RationalBandTransfer)
if [[ $mode == --joint ]]; then
  cp "$here/AxiomMathBand.lean" .
  modules+=(AxiomMathBand)
fi
for module in "${modules[@]}"; do
  sha256sum "$module.lean"
  lean -j2 -o "$module.olean" "$module.lean"
  leanchecker --verbose "$module"
done
