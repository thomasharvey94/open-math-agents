#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
if ! command -v lake >/dev/null; then export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"; fi
cd "$stage"
scratch=$(mktemp -d)
trap 'rm -f "$scratch/Audit.lean"; rmdir "$scratch"' EXIT
cat "$here/QuotaComparison.lean" > "$scratch/Audit.lean"
echo '#print axioms InspectionQuota.compare_word_exhaustions' >> "$scratch/Audit.lean"
lake env lean -DautoImplicit=false "$scratch/Audit.lean"
