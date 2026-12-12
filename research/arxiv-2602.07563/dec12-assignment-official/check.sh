#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}
checker=$(cd "${OMA_CHECKER:-$here/../run-392/current-checker}" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export OMA_FC="$scratch/project"
git -c advice.detachedHead=false clone --quiet --shared "$stage" "$OMA_FC"
mkdir -p "$OMA_FC/.lake" "$scratch/input"
ln -s "$stage/.lake/packages" "$OMA_FC/.lake/packages"
cd "$scratch/input"
cp -r "$checker/tools" .
ln -s "$checker/data" data
for d in statements reductions proofs; do
  ln -s "$here/$d" "$d"
done
for f in "$@"; do
  case "$f" in
    R2) path=reductions/arxiv-2602.07563.R1.H3.R2.lean; dest=reduction;;
    H1|H2) path="proofs/arxiv-2602.07563.R1.H3.R2.$f.lean"; dest="$f";;
    *) echo "Expected R2, H1 or H2"; exit 2;;
  esac
  bash tools/check.sh "$path" "$here/$dest-verdict.json"
  sha256sum "$path"
done
