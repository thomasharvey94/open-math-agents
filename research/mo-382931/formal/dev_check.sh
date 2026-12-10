#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
stage=$(cd "${1:?Usage: dev_check.sh path/to/pinned-formal-conjectures}" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
if [[ -d "$here/../../lean/lean-4.33.1-linux/bin" ]]; then export PATH="$here/../../lean/lean-4.33.1-linux/bin:$PATH"; fi
cd "$stage"
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
mkdir -p "$build/OMAStatements"
cp "$here/statements/mo-382931.lean" "$build/OMAStatements/S_mo_382931.lean"
lake env lean --root="$build" -j 1 -o "$build/OMAStatements/S_mo_382931.olean" "$build/OMAStatements/S_mo_382931.lean"
lake env lean --root="$here" -j 1 "$here/proofs/mo-382931.lean"
lake env lean --root="$here" -j 1 "$here/Pasting.lean"
