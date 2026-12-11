#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
stage=$(mktemp -d)
trap 'rm -f "$stage"/*.lean "$stage"/*.olean; rmdir "$stage"' EXIT
export LEAN_PATH="$stage:$(lake env printenv LEAN_PATH)"
cd "$stage"
cp "$here"/{Construct,ChainCount,ChainConnectivity,ChainReliability}.lean .
lean -j 1 -DautoImplicit=false -o Construct.olean Construct.lean &
build_construct=$!
lean -j 1 -DautoImplicit=false -o ChainCount.olean ChainCount.lean
wait "$build_construct"
lean -j 1 -DautoImplicit=false -o ChainConnectivity.olean ChainConnectivity.lean
lean -j 1 -DautoImplicit=false ChainReliability.lean
