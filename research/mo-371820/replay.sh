#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
mkdir "$out/OMAStatements"
if [[ -d "$here/../lean/lean-4.33.1-linux/bin" ]]; then
  export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
fi
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
exe="$(lake env lean --print-prefix)/bin/lean"
cp "$here/S_mo_371820.lean" "$out/OMAStatements/"
cp "$here/Coupled.lean" "$here/Audit.lean" "$out/"
"$exe" -j 1 -R "$out" -o "$out/OMAStatements/S_mo_371820.olean" "$out/OMAStatements/S_mo_371820.lean"
"$exe" -j 1 -DautoImplicit=false -R "$out" -o "$out/Coupled.olean" "$out/Coupled.lean"
"$exe" -j 1 -R "$out" "$out/Audit.lean"
