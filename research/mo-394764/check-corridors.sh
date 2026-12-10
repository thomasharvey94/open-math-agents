#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
out=$(mktemp -d "${TMPDIR:-/tmp}/corridor-screen.XXXXXXXX")
cp "$here/CorridorScreen.lean" "$out/CorridorScreen.lean"
cat >> "$out/CorridorScreen.lean" <<'LEAN'
#print axioms CorridorScreen.strict_straddles_cross
#print axioms CorridorScreen.count_hits_le_candidates
#print axioms CorridorScreen.count_hits_le_triangle_load
LEAN
cd "$stage"
lake env lean -j 1 -DautoImplicit=false -R "$out" -o "$out/CorridorScreen.olean" "$out/CorridorScreen.lean"
