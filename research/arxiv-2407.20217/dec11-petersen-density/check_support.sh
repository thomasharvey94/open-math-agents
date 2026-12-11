#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
audit=$(mktemp --suffix=.lean)
trap 'rm -f "$audit"' EXIT
cat "$here/Support.lean" > "$audit"
echo '#print axioms NetworkSupport.segment_support' >> "$audit"
echo '#print axioms NetworkSupport.hasDerivAt_value' >> "$audit"
echo '#print axioms NetworkSupport.directional_eq_dot' >> "$audit"
echo '#print axioms NetworkSupport.zero_barycentre' >> "$audit"
echo '#print axioms NetworkSupport.conditional_barycentre' >> "$audit"
echo '#print axioms NetworkSupport.greedy_box' >> "$audit"
echo '#print axioms NetworkSupport.prune_box' >> "$audit"
lake env lean -j 1 -DautoImplicit=false "$audit"
