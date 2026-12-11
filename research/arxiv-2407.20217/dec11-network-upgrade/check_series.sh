#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
audit=$(mktemp --suffix=.lean)
trap 'rm -f "$audit"' EXIT
cat "$here/UpgradeDecision.lean" > "$audit"
tail -n +2 "$here/Series.lean" >> "$audit"
echo '#print axioms AllTerminalSeries.weighted_subset_reduction' >> "$audit"
echo '#print axioms AllTerminalSeries.homogeneous_effective' >> "$audit"
echo '#print axioms AllTerminalSeries.effective_odds' >> "$audit"
echo '#print axioms AllTerminalSeries.lift_best' >> "$audit"
echo '#print axioms AllTerminalSeries.doubled_design' >> "$audit"
lake env lean -j 1 -DautoImplicit=false "$audit"
