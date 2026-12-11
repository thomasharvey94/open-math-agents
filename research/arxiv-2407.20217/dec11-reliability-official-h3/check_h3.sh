#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
staged=$(cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}" && pwd)
reduction=$(cd "${OMA_REDUCTION:-$here/../run-392}" && pwd)
checker=$(cd "${OMA_CHECKER:-$reduction/current-checker}" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export OMA_FC="$scratch/project"
git -c advice.detachedHead=false clone --quiet --shared "$staged" "$OMA_FC"
mkdir -p "$OMA_FC/.lake" "$scratch/input/statements" "$scratch/input/reductions"
ln -s "$staged/.lake/packages" "$OMA_FC/.lake/packages"
cd "$scratch/input"
cp -r "$checker/tools" .
ln -s "$checker/data" data
cp "$reduction/upstream.lean" statements/arxiv-2407.20217.lean
cp "$reduction/reductions/arxiv-2407.20217.R1.lean" reductions/
ln -s "$here/proofs" proofs
bash tools/check.sh proofs/arxiv-2407.20217.R1.H3.lean "$here/proof-verdict.json"
sha256sum statements/arxiv-2407.20217.lean reductions/arxiv-2407.20217.R1.lean proofs/arxiv-2407.20217.R1.H3.lean
