#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
stage=$(cd "${1:?Usage: check-marker-lean.sh path/to/pinned-Mathlib-project}" && pwd)
if [[ -d "$here/../../lean/lean-4.33.1-linux/bin" ]]; then export PATH="$here/../../lean/lean-4.33.1-linux/bin:$PATH"; fi
cd "$stage"
lake env lean --root="$here" -j 1 "$here/MarkerBounds.lean"
