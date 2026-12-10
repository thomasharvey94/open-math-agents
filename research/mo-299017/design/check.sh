#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
project=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
if ! command -v lake >/dev/null; then
    export PATH="$here/../../lean/lean-4.33.1-linux/bin:$PATH"
fi
cd "$project"
lake env lean -j 1 -DautoImplicit=false "$here/BudgetAlgebra.lean"
