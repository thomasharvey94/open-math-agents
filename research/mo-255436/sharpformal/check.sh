#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ ${1:-} = --help ]]; then
  echo "Usage: bash check.sh [BUILT_LAKE_PROJECT] [OUTPUT_DIRECTORY] [MODULE]"
  echo "MATHLIB_PROJECT and LEAN_BUILD_DIR may supply the first two paths."
  echo "The default checks every module in a fresh temporary directory."
  exit 0
fi
project=${1:-${MATHLIB_PROJECT:-}}
if [[ -z "$project" ]]; then
  local_project="/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project"
  if [[ -f lakefile.toml || -f lakefile.lean ]]; then project=$PWD
  elif [[ -d "$local_project" ]]; then project=$local_project
  else echo "Pass a built Lake project containing Mathlib, or set MATHLIB_PROJECT." >&2; exit 2; fi
fi
output=${2:-${LEAN_BUILD_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/sharp-clipping.XXXXXXXX")}}
mkdir -p "$output"
output=$(cd "$output" && pwd)
echo "Lean build directory: $output"
local_tools="$here/../../lean/lean-4.33.1-linux/bin"
if [[ -x "$local_tools/lake" ]] && ! command -v lake >/dev/null; then export PATH="$local_tools:$PATH"; fi
cd "$project"
export LEAN_PATH="$output:$(lake env printenv LEAN_PATH)"
prefix=$(lake env lean --print-prefix)
case "${3:-all}" in
  all) modules=(SharpClipping UnequalClipping GaussianMarginals FixedCovariance) ;;
  SharpClipping) modules=(SharpClipping) ;;
  UnequalClipping)
    modules=(UnequalClipping)
    if [[ ! -f "$output/SharpClipping.olean" || "$here/SharpClipping.lean" -nt "$output/SharpClipping.olean" ]]; then
      modules=(SharpClipping UnequalClipping)
    fi ;;
  GaussianMarginals)
    modules=(GaussianMarginals)
    if [[ ! -f "$output/UnequalClipping.olean" || ! -f "$output/SharpClipping.olean" ||
          "$here/UnequalClipping.lean" -nt "$output/UnequalClipping.olean" ||
          "$here/SharpClipping.lean" -nt "$output/SharpClipping.olean" ||
          "$output/SharpClipping.olean" -nt "$output/UnequalClipping.olean" ]]; then
      modules=(SharpClipping UnequalClipping GaussianMarginals)
    fi ;;
  FixedCovariance)
    modules=(FixedCovariance)
    if [[ ! -f "$output/SharpClipping.olean" || "$here/SharpClipping.lean" -nt "$output/SharpClipping.olean" ]]; then
      modules=(SharpClipping FixedCovariance)
    fi ;;
  *) echo "Expected all, SharpClipping, UnequalClipping, GaussianMarginals, or FixedCovariance." >&2; exit 2 ;;
esac
for module in "${modules[@]}"; do
  "$prefix/bin/lean" -j 1 -R "$here" -o "$output/$module.olean" "$here/$module.lean"
done
