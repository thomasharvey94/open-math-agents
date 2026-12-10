#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}
upstream=$(cd "$here/../dec06-third-target" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/signal-oma.XXXXXXXX")
export OMA_FC="$scratch/project"
git -c advice.detachedHead=false clone --quiet --shared "$stage" "$OMA_FC"
mkdir -p "$OMA_FC/.lake" "$scratch/inputs"
ln -s "$stage/.lake/packages" "$OMA_FC/.lake/packages"
cd "$scratch/inputs"
cp -r "$upstream/tools" .
ln -s "$upstream/data" data
mkdir statements proofs
cp "$here/statements/mo-269876.lean" statements/
cp "$here/proofs/mo-269876.lean" proofs/
bash tools/check.sh statements/mo-269876.lean "$here/statement-verdict.json"
bash tools/check.sh proofs/mo-269876.lean "$here/proof-verdict.json"
