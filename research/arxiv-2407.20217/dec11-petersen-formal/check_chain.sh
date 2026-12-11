#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
stage=$(mktemp -d)
trap 'rm -f "$stage/Construct.olean" "$stage/Construct.lean" "$stage/ChainConnectivity.lean"; rmdir "$stage"' EXIT
cp "$here/Construct.lean" "$here/ChainConnectivity.lean" "$stage"
export LEAN_PATH="$stage:$(lake env printenv LEAN_PATH)"
cd "$stage"
lean -j 1 -DautoImplicit=false -o Construct.olean Construct.lean
lean -j 1 -DautoImplicit=false ChainConnectivity.lean
