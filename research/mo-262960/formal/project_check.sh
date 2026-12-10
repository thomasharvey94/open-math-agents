#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 2 ]]; then
  printf 'Usage: %s /path/to/pinned-project /path/to/checker-with-catalog\n' "$0" >&2
  exit 2
fi
pinned=$(cd "$1" && pwd)
checker=$(cd "$2" && pwd)
scratch=$(mktemp -d)
export OMA_FC="$scratch/project"
git -c advice.detachedHead=false clone --quiet --shared "$pinned" "$OMA_FC"
mkdir -p "$OMA_FC/.lake" "$scratch/inputs"
ln -s "$pinned/.lake/packages" "$OMA_FC/.lake/packages"
cd "$scratch/inputs"
cp -r "$checker/tools" .
ln -s "$checker/data" data
ln -s "$here/statements" statements
ln -s "$here/proofs" proofs
bash tools/check.sh statements/mo-262960.lean "$here/statement-verdict.json"
bash tools/check.sh proofs/mo-262960.lean "$here/proof-verdict.json"
