#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
out=${2:-$(mktemp -d "${TMPDIR:-/tmp}/prefix-coder.XXXXXXXX")}
mkdir -p "$out/OMAStatements"
out=$(cd "$out" && pwd)
if ! command -v lake >/dev/null; then export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"; fi
cd "$stage"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean="$(lake env lean --print-prefix)/bin/lean"
if [[ ! -f "$out/OMAStatements/S_mo_140702.olean" ]] || ! cmp -s "$here/statements/mo-140702.lean" "$out/OMAStatements/S_mo_140702.lean"; then
  cp "$here/statements/mo-140702.lean" "$out/OMAStatements/S_mo_140702.lean"
  "$lean" -j 1 -DautoImplicit=false -R "$out" -o "$out/OMAStatements/S_mo_140702.olean" "$out/OMAStatements/S_mo_140702.lean"
fi
cp "$here/proofs/mo-140702.lean" "$out/PrefixProof.lean"
echo '#print axioms OMA.solution' >> "$out/PrefixProof.lean"
"$lean" -j 1 -DautoImplicit=false -R "$out" -o "$out/PrefixProof.olean" "$out/PrefixProof.lean"
