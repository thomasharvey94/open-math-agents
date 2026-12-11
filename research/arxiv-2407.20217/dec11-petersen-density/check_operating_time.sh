#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
cat "$here/OperatingTime.lean" > "$tmp"
echo '#print axioms NetworkOperatingTime.weighted_advantage' >> "$tmp"
lake env lean -j 1 -DautoImplicit=false "$tmp"
