#!/usr/bin/env bash
set -eu
if [[ $# != 1 ]]; then
  printf 'Usage: %s /path/to/pinned-lake-project\n' "$0" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$here/.." && pwd)
project=$(cd "$1" && pwd)
build=$(mktemp -d "${TMPDIR:-/tmp}/duffing-companion.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
cd "$project"
lake env bash -eu -s -- "$here" "$formal" "$build" <<'CHECK'
here=$1
formal=$2
build=$3
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$build/OMAStatements"
cp "$formal/statements/mo-382717.lean" "$build/OMAStatements/S_mo_382717.lean"
lean --root="$build" -j 1 -o "$build/OMAStatements/S_mo_382717.olean" "$build/OMAStatements/S_mo_382717.lean"
cp "$formal/proofs/mo-382717.lean" "$build/DuffingProof.lean"
lean --root="$build" -j 1 -o "$build/DuffingProof.olean" "$build/DuffingProof.lean"
cp "$here/Sheared.lean" "$build/ShearedAudit.lean"
printf '\n#print axioms DuffingSheared.propagate\n#print axioms DuffingSheared.piece_peak\n' >> "$build/ShearedAudit.lean"
lean --root="$build" -j 1 "$build/ShearedAudit.lean"
CHECK
