#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
out=${2:-$(mktemp -d "${TMPDIR:-/tmp}/mesh-lean.XXXXXXXX")}
mkdir -p "$out/OMAStatements"
out=$(cd "$out" && pwd)
if ! command -v lake >/dev/null && [[ -x "$here/../lean/lean-4.33.1-linux/bin/lake" ]]; then
  export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
fi
cd "$project"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean="$(lake env lean --print-prefix)/bin/lean"
if [[ ! -f "$out/OMAStatements/S_mo_456431.olean" || "$here/statements/mo-456431.lean" -nt "$out/OMAStatements/S_mo_456431.olean" ]]; then
  cp "$here/statements/mo-456431.lean" "$out/OMAStatements/S_mo_456431.lean"
  "$lean" -j 1 -DautoImplicit=false -R "$out" -o "$out/OMAStatements/S_mo_456431.olean" "$out/OMAStatements/S_mo_456431.lean"
fi
[[ ${3:-all} != statement ]] || exit 0
cp "$here/proofs/mo-456431.lean" "$out/Mesh.lean"
echo '#print axioms OMA.solution' >> "$out/Mesh.lean"
"$lean" -j 1 -DautoImplicit=false -R "$out" -o "$out/Mesh.olean" "$out/Mesh.lean"
"$lean" -j 1 -DautoImplicit=false -R "$here" -o "$out/FaceBounds.olean" "$here/FaceBounds.lean"
"$lean" -j 1 -DautoImplicit=false -R "$here" -o "$out/Intrinsic.olean" "$here/Intrinsic.lean"
