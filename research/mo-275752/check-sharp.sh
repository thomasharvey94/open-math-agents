#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=${MATHLIB_PROJECT:-$PWD}
statement=${1:-$project/statements/mo-275752.lean}
statement=$(realpath "$statement")
cd "$project"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/OMAStatements"
cp "$statement" "$out/OMAStatements/S_mo_275752.lean"
cp "$here/MaskRobust.lean" "$here/RobustConnection.lean" "$out"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
leanBin=$(lake env which lean)
for name in OMAStatements/S_mo_275752 MaskRobust RobustConnection; do
    "$leanBin" -j 1 -DautoImplicit=false -R "$out" -o "$out/$name.olean" "$out/$name.lean"
done
