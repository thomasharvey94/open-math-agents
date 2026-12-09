#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=${1:-${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}}
out=${2:-$(mktemp -d "${TMPDIR:-/tmp}/kalman-lean.XXXXXXXX")}
mkdir -p "$out/OMAStatements"
out=$(cd "$out" && pwd)
if ! command -v lake >/dev/null && [[ -x "$here/../../lean/lean-4.33.1-linux/bin/lake" ]]; then
  export PATH="$here/../../lean/lean-4.33.1-linux/bin:$PATH"
fi
cd "$project"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean="$(lake env lean --print-prefix)/bin/lean"
cp "$here/statements/mo-425432.lean" "$out/OMAStatements/S_mo_425432.lean"
if [[ ! -f "$out/OMAStatements/S_mo_425432.olean" || "$here/statements/mo-425432.lean" -nt "$out/OMAStatements/S_mo_425432.olean" ]]; then
  "$lean" -j 1 -DautoImplicit=false -R "$out" -o "$out/OMAStatements/S_mo_425432.olean" "$out/OMAStatements/S_mo_425432.lean"
fi
[[ ${3:-all} != statement ]] || exit 0
if [[ ! -f "$out/Kalman.olean" || "$here/proofs/mo-425432.lean" -nt "$out/Kalman.olean" || "$out/OMAStatements/S_mo_425432.olean" -nt "$out/Kalman.olean" ]]; then
  cp "$here/proofs/mo-425432.lean" "$out/Kalman.lean"
  echo '#print axioms OMA.solution' >> "$out/Kalman.lean"
  "$lean" -j 1 -R "$out" -o "$out/Kalman.olean" "$out/Kalman.lean"
fi
if [[ ! -f "$out/GaussianRisk.olean" || "$here/GaussianRisk.lean" -nt "$out/GaussianRisk.olean" || "$out/Kalman.olean" -nt "$out/GaussianRisk.olean" ]]; then
  "$lean" -j 1 -R "$here" -o "$out/GaussianRisk.olean" "$here/GaussianRisk.lean"
fi
if [[ ! -f "$out/GenericGains.olean" || "$here/GenericGains.lean" -nt "$out/GenericGains.olean" || "$out/Kalman.olean" -nt "$out/GenericGains.olean" ]]; then
  "$lean" -j 1 -R "$here" -o "$out/GenericGains.olean" "$here/GenericGains.lean"
fi
if [[ ! -f "$out/ForwardDensity.olean" || "$here/ForwardDensity.lean" -nt "$out/ForwardDensity.olean" || "$out/Kalman.olean" -nt "$out/ForwardDensity.olean" ]]; then
  "$lean" -j 1 -R "$here" -o "$out/ForwardDensity.olean" "$here/ForwardDensity.lean"
fi
if [[ ! -f "$out/FrobeniusRisk.olean" || "$here/FrobeniusRisk.lean" -nt "$out/FrobeniusRisk.olean" || "$out/GaussianRisk.olean" -nt "$out/FrobeniusRisk.olean" ]]; then
  "$lean" -j 1 -R "$here" -o "$out/FrobeniusRisk.olean" "$here/FrobeniusRisk.lean"
fi
