#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
audit=$(mktemp --suffix=.lean)
trap 'rm -f "$audit"' EXIT
cat "$here/UpgradeDecision.lean" > "$audit"
echo '#print axioms UpgradeDecision.optimal_upgrade' >> "$audit"
echo '#print axioms UpgradeDecision.threshold_tie' >> "$audit"
echo '#print axioms UpgradeDecision.equal_survival_ties' >> "$audit"
lake env lean -j 1 -DautoImplicit=false "$audit"
