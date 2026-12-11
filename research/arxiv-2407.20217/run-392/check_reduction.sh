#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}
tools_root="${OMA_CHECKER:-$here/current-checker}"
tools_root=$(cd "$tools_root" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
scratch=$(mktemp -d)
export OMA_FC="$scratch/project"
git -c advice.detachedHead=false clone --quiet --shared "$stage" "$OMA_FC"
mkdir -p "$OMA_FC/.lake" "$scratch/input"
ln -s "$stage/.lake/packages" "$OMA_FC/.lake/packages"
cd "$scratch/input"
cp -r "$tools_root/tools" .
ln -s "$tools_root/data" data
mkdir statements reductions
cp "$here/upstream.lean" statements/arxiv-2407.20217.lean
cp "$here/reductions/arxiv-2407.20217.R1.lean" reductions/
bash tools/check.sh reductions/arxiv-2407.20217.R1.lean "$here/reduction-verdict.json"
