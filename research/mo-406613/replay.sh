#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ -d "$here/../lean/lean-4.33.1-linux/bin" ]]; then
  export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
fi
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
exe="$(lake env lean --print-prefix)/bin/lean"
out=$(mktemp -d)
cp "$here/CausalPatch.lean" "$out/"
cd "$out"
"$exe" -j 1 -DautoImplicit=false -R "$out" -o CausalPatch.olean CausalPatch.lean
