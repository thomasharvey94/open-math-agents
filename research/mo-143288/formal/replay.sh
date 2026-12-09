#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 ]]; then
  printf 'Usage: bash replay.sh /path/to/pinned/formal-conjectures\n' >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
cd "$1"
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
if [[ $(git rev-parse HEAD) != "$pin" ]]; then
  printf 'Expected formal-conjectures commit %s\n' "$pin" >&2
  exit 2
fi
scratch=$(mktemp -d)
trap 'rm -r -- "$scratch"' EXIT
mkdir "$scratch/OMAStatements"
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
cp "$here/statements/mo-143288.lean" "$scratch/OMAStatements/S_mo_143288.lean"
lean --root="$scratch" -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -o "$scratch/OMAStatements/S_mo_143288.olean" "$scratch/OMAStatements/S_mo_143288.lean"
cp "$here/proofs/mo-143288.lean" "$scratch/Solution.lean"
printf '\n#print axioms OMA.solution\n' >> "$scratch/Solution.lean"
lean --root="$scratch" -DautoImplicit=false -DrelaxedAutoImplicit=false "$scratch/Solution.lean"
if [[ -f "$here/NormalizedLift.lean" ]]; then
  cp "$here/NormalizedLift.lean" "$scratch/NormalizedLift.lean"
  printf '\n#print axioms GraphPreconditioner.normalized_lift_bound\n#print axioms GraphPreconditioner.approximate_action_bounds\n' >> "$scratch/NormalizedLift.lean"
  lean --root="$scratch" -DautoImplicit=false -DrelaxedAutoImplicit=false "$scratch/NormalizedLift.lean"
fi
