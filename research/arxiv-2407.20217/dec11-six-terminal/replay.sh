#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ -d "$here/../lean/lean-4.33.1-linux/bin" ]]; then
  export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
fi
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
out=$(mktemp -d)
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
exe="$(lake env lean --print-prefix)/bin/lean"
cp "$here/Reliability.lean" "$out/"
cd "$out"
"$exe" -j 1 -DautoImplicit=false -o Reliability.olean Reliability.lean
if [[ -f "$here/ProfileAudit.lean" ]]; then
  cp "$here/ProfileAudit.lean" "$out/"
  "$exe" -j 1 -DautoImplicit=false -o ProfileAudit.olean ProfileAudit.lean
fi
