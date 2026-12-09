#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
out=${2:-$(mktemp -d "${TMPDIR:-/tmp}/prolate-variation.XXXXXXXX")}
mkdir -p "$out"
out=$(cd "$out" && pwd)
if ! command -v lake >/dev/null && [[ -x "$here/../../lean/lean-4.33.1-linux/bin/lake" ]]; then
  export PATH="$here/../../lean/lean-4.33.1-linux/bin:$PATH"
fi
cd "$project"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean="$(lake env lean --print-prefix)/bin/lean"
"$lean" -j 1 -DautoImplicit=false -R "$here" -o "$out/FirstVariation.olean" "$here/FirstVariation.lean"
"$lean" -j 1 -DautoImplicit=false -R "$here" -o "$out/Jacobi.olean" "$here/Jacobi.lean"
