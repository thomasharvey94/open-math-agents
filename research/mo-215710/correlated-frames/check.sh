#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
audit=$(mktemp --suffix=.lean)
trap 'rm -f "$audit"' EXIT
cat "$here/GaussianField.lean" > "$audit"
echo '#print axioms GaussianField.rows_independent' >> "$audit"
echo '#print axioms GaussianField.groups_independent' >> "$audit"
echo '#print axioms GaussianField.precision_rows' >> "$audit"
lake env lean -j 1 -DautoImplicit=false "$audit"
