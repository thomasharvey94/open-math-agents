#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
out=/tmp/signal-269876-check
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
exe="$(lake env lean --print-prefix)/bin/lean"
cp "$here/Likelihood.lean" "$out/"
"$exe" -j 1 -DautoImplicit=false -R "$out" -o "$out/Likelihood.olean" "$out/Likelihood.lean"
