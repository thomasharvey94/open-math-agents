#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
out=${2:-$(mktemp -d "${TMPDIR:-/tmp}/detector-rank.XXXXXXXX")}
mkdir -p "$out"
out=$(cd "$out" && pwd)
if ! command -v lake >/dev/null; then export PATH="$here/../../lean/lean-4.33.1-linux/bin:$PATH"; fi
cd "$stage"
cp "$here/RankAudit.lean" "$out/RankAudit.lean"
lake env lean -j 1 -DautoImplicit=false -R "$out" -o "$out/RankAudit.olean" "$out/RankAudit.lean"
