#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
if [[ -d "$here/../../lean/lean-4.33.1-linux/bin" ]]; then export PATH="$here/../../lean/lean-4.33.1-linux/bin:$PATH"; fi
oma=$(cd "${1:?Usage: project_check.sh upstream-code-root pinned-formal-conjectures}" && pwd)
pinned=$(cd "${2:?Pass the pinned formal-conjectures project with its installed Mathlib cache}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
git -c advice.detachedHead=false clone --quiet --shared "$pinned" "$tmp/project"
mkdir -p "$tmp/project/.lake" "$tmp/submission"
ln -s "$pinned/.lake/packages" "$tmp/project/.lake/packages"
cp -r "$oma/tools" "$tmp/submission/tools"
ln -s "$oma/data" "$tmp/submission/data"
ln -s "$here/statements" "$tmp/submission/statements"
ln -s "$here/proofs" "$tmp/submission/proofs"
export OMA_FC="$tmp/project"
cd "$tmp/submission"
bash tools/check.sh statements/mo-382931.lean "$here/statement-verdict.json"
bash tools/check.sh proofs/mo-382931.lean "$here/proof-verdict.json"
