#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=${1:?Pass the built project with its pinned Mathlib}
source=${2:-"$here/statements/mo-255436.lean"}
out=$(mktemp -d "${TMPDIR:-/tmp}/clipping-root.XXXXXXXX")
mkdir -p "$out/OMAStatements"
cp "$source" "$out/OMAStatements/S_mo_255436.lean"
cp "$here/proofs/mo-255436.lean" "$out/ClippingProof.lean"
printf '\n#print axioms OMA.solution\n' >> "$out/ClippingProof.lean"
if ! command -v lake >/dev/null; then export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"; fi
cd "$project"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean="$(lake env lean --print-prefix)/bin/lean"
"$lean" -j 1 -DautoImplicit=false -R "$out" -o "$out/OMAStatements/S_mo_255436.olean" "$out/OMAStatements/S_mo_255436.lean"
"$lean" -j 1 -DautoImplicit=false -R "$out" "$out/ClippingProof.lean"
