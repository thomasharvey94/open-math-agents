#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  printf 'Usage: %s /path/to/pinned-lake-project\n' "$0" >&2
  exit 2
fi
cd "$1"
lake env lean -j 1 "$here/statements/mo-206512.lean"
lake env lean -j 1 "$here/PatchAlgebra.lean"
