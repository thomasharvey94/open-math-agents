#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
upstream=${2:-"$here/../dec06-third-target"}
stage=$(cd "$stage" && pwd)
upstream=$(cd "$upstream" && pwd)
if ! command -v lake >/dev/null && [[ -x "$here/../lean/lean-4.33.1-linux/bin/lake" ]]; then
  export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
fi
scratch=$(mktemp -d "${TMPDIR:-/tmp}/stochastic-density-oma.XXXXXXXX")
export OMA_FC="$scratch/project"
git -c advice.detachedHead=false clone --quiet --shared "$stage" "$OMA_FC"
mkdir -p "$OMA_FC/.lake" "$scratch/inputs"
ln -s "$stage/.lake/packages" "$OMA_FC/.lake/packages"
cd "$scratch/inputs"
cp -r "$upstream/tools" .
ln -s "$upstream/data" data
ln -s "$here/statements" statements
ln -s "$here/proofs" proofs
bash tools/check.sh statements/mo-448123.lean "$here/statement-verdict.json"
bash tools/check.sh proofs/mo-448123.lean "$here/proof-verdict.json"
