#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  printf 'Usage: %s /path/to/pinned-lake-project\n' "$0" >&2
  exit 2
fi
pinned=$(cd "$1" && pwd)
build=$(mktemp -d)
cd "$here"
export LEAN_PATH="$build:$(cd "$pinned" && lake env printenv LEAN_PATH)"
lean -j 1 -o "$build/FluidMoment.olean" FluidMoment.lean
lean -j 1 Density.lean
