#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  printf 'Usage: %s /path/to/pinned-lake-project\n' "$0" >&2
  exit 2
fi
pinned=$(cd "$1" && pwd)
work=$(mktemp -d)
trap 'rm -f -- "$work/OMAStatements/S_mo_46219.lean" "$work/OMAStatements/S_mo_46219.olean"; rmdir -- "$work/OMAStatements" "$work"' EXIT
mkdir "$work/OMAStatements"
cp "$here/statements/mo-46219.lean" "$work/OMAStatements/S_mo_46219.lean"
export LEAN_PATH="$work:$(cd "$pinned" && lake env printenv LEAN_PATH)"
cd "$work"
lean -j 1 -o OMAStatements/S_mo_46219.olean OMAStatements/S_mo_46219.lean
lean -j 1 "$here/proofs/mo-46219.lean"
