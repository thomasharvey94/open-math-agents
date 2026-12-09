#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
project="${OMA_FC:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
testdir=$(mktemp -d)
trap 'rm -f "$testdir/SingularWave.olean"; rmdir "$testdir"' EXIT
cd "$project"
export LEAN_PATH="$testdir:$(lake env printenv LEAN_PATH)"
cd "$here"
lean -j 1 -o "$testdir/SingularWave.olean" SingularWave.lean
lean -j 1 FiniteBox.lean
