#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
out=${2:-$(mktemp -d "${TMPDIR:-/tmp}/road-lean.XXXXXXXX")}
mkdir -p "$out/OMAStatements"
out=$(cd "$out" && pwd)
if ! command -v lake >/dev/null && [[ -x "$here/../../lean/lean-4.33.1-linux/bin/lake" ]]; then
  export PATH="$here/../../lean/lean-4.33.1-linux/bin:$PATH"
fi
cd "$project"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean="$(lake env lean --print-prefix)/bin/lean"
cp "$here/statements/mo-98088.lean" "$out/OMAStatements/S_mo_98088.lean"
if [[ ! -f "$out/OMAStatements/S_mo_98088.olean" || "$here/statements/mo-98088.lean" -nt "$out/OMAStatements/S_mo_98088.olean" ]]; then
  "$lean" -j 1 -DautoImplicit=false -R "$out" -o "$out/OMAStatements/S_mo_98088.olean" "$out/OMAStatements/S_mo_98088.lean"
fi
[[ ${3:-all} != statement ]] || exit 0
if [[ ! -f "$out/Road.olean" || "$here/proofs/mo-98088.lean" -nt "$out/Road.olean" || "$out/OMAStatements/S_mo_98088.olean" -nt "$out/Road.olean" ]]; then
  cp "$here/proofs/mo-98088.lean" "$out/Road.lean"
  echo '#print axioms OMA.solution' >> "$out/Road.lean"
  "$lean" -j 1 -R "$out" -o "$out/Road.olean" "$out/Road.lean"
fi
previous=Road
for module in Optimum Normalization Global Divergence; do
  if [[ ! -f "$out/$module.olean" || "$here/$module.lean" -nt "$out/$module.olean" || "$out/$previous.olean" -nt "$out/$module.olean" ]]; then
    "$lean" -j 1 -R "$here" -o "$out/$module.olean" "$here/$module.lean"
  fi
  previous=$module
done
if [[ ! -f "$out/Attainment.olean" || "$here/Attainment.lean" -nt "$out/Attainment.olean" || "$out/Global.olean" -nt "$out/Attainment.olean" ]]; then
  "$lean" -j 1 -R "$here" -o "$out/Attainment.olean" "$here/Attainment.lean"
fi
