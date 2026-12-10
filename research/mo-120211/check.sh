#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
out=${2:-$(mktemp -d "${TMPDIR:-/tmp}/maclane.XXXXXXXX")}
mkdir -p "$out"
out=$(cd "$out" && pwd)
python3 "$here/fetch.py" "$out"
if ! command -v lake >/dev/null; then export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"; fi
cd "$stage"
mathlib=.lake/packages/mathlib
if [[ ! -d "$mathlib/Mathlib" ]]; then mathlib=.; fi
expected=0df444a360eaa60ab8c11dca51a86af692955474
if [[ $(git -C "$mathlib" rev-parse HEAD) != "$expected" ]]; then
  echo "Expected Mathlib commit $expected" >&2
  exit 1
fi
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean="$(lake env lean --print-prefix)/bin/lean"
"$lean" --version | grep -F 'version 4.33.1'
compile() {
  local mod=$1
  if ! "$lean" -j 1 -s 65536 -DmaxHeartbeats=0 -DautoImplicit=false -R "$out" \
        -o "$out/$mod.olean" "$out/$mod.lean" >"$out/$mod.log" 2>&1; then
    tail -50 "$out/$mod.log" >&2
    return 1
  fi
  echo "Compiled $mod"
}
compile OMAStatements/S_mo_120211
compile OMAReductions/R_mo_120211_R1
pids=()
for i in 1 2 3 4; do compile "Child$i" & pids+=("$!"); done
status=0
for pid in "${pids[@]}"; do wait "$pid" || status=1; done
[[ $status == 0 ]] || exit 1
cp "$here/Root.lean" "$out/Root.lean"
compile Root
cat "$out/Root.log"
grep -Fxq "'AttributedRoots.macLane' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Root.log"
