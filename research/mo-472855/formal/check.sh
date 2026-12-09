#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
local_project="/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project"
project=${MATHLIB_PROJECT:-${OMA_FC:-}}
output=${LEAN_BUILD_DIR:-}
modules=()

usage() {
  cat <<'HELP'
Usage: check.sh [--project DIR] [--out DIR | --temp] [MODULE ...]
DIR must be a built Lake project with Mathlib on its import path.
The reference build uses Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Set MATHLIB_PROJECT or pass --project to select it. LEAN_BUILD_DIR sets the output
directory; --temp makes a fresh temporary directory. The default output is formal/build.
Without module names, the script verifies all five files.
HELP
}

while (($#)); do
  case "$1" in
    --project) project=${2:?--project needs a directory}; shift 2 ;;
    --out) output=${2:?--out needs a directory}; shift 2 ;;
    --temp) output=$(mktemp -d "${TMPDIR:-/tmp}/hadamard-lean.XXXXXXXX"); shift ;;
    -h|--help) usage; exit 0 ;;
    HadamardBent|Codebook|RowMajor|OrderTwelve|FlatCriterion) modules+=("$1"); shift ;;
    *) echo "Unknown option or module: $1" >&2; usage >&2; exit 2 ;;
  esac
done

if [[ -z "$project" ]]; then
  if [[ -d "$local_project" ]]; then project=$local_project
  elif [[ -f lakefile.toml || -f lakefile.lean ]]; then project=$PWD
  else echo "Pass --project DIR for a built Mathlib project." >&2; exit 2; fi
fi
project=$(cd "$project" && pwd)
local_tools="$here/../../lean/lean-4.33.1-linux/bin"
if [[ -x "$local_tools/lake" ]] && { [[ "$project" = "$local_project" ]] || ! command -v lake >/dev/null; }; then
  export PATH="$local_tools:$PATH"
fi
output=${output:-"$here/build"}
mkdir -p "$output"
output=$(cd "$output" && pwd)
cd "$project"
libraries=$(lake env printenv LEAN_PATH)
lean_prefix=$(lake env lean --print-prefix)
export LEAN_PATH="$output:$libraries"
echo "Lean build directory: $output"

compile() {
  local module=$1 source_dir="$here"
  if [[ "$module" = FlatCriterion ]]; then source_dir="$here/../order36"; fi
  "$lean_prefix/bin/lean" -j 1 -R "$source_dir" -o "$output/$module.olean" "$source_dir/$module.lean"
}
if ((${#modules[@]} == 0)); then
  modules=(HadamardBent Codebook RowMajor OrderTwelve FlatCriterion)
fi
for module in "${modules[@]}"; do
  case "$module" in
    Codebook|RowMajor|OrderTwelve)
      if [[ ! -f "$output/HadamardBent.olean" || "$here/HadamardBent.lean" -nt "$output/HadamardBent.olean" ]]; then
        compile HadamardBent
      fi ;;
  esac
  compile "$module"
done
