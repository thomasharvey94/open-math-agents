#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage=${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "$stage"
out=${PEARSON_CHECK_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/pearson-modules.XXXXXXXX")}
mkdir -p "$out/OMAStatements"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean="$(lake env lean --print-prefix)/bin/lean"
if ! cmp -s "$here/statements/mo-215710.lean" "$out/OMAStatements/S_mo_215710.lean" || [[ "$out/OMAStatements/S_mo_215710.lean" -nt "$out/OMAStatements/S_mo_215710.olean" ]]; then
  cp "$here/statements/mo-215710.lean" "$out/OMAStatements/S_mo_215710.lean"
  "$lean" -j 1 -DautoImplicit=false -R "$out" -o "$out/OMAStatements/S_mo_215710.olean" "$out/OMAStatements/S_mo_215710.lean"
fi
for pair in 'bounds PearsonBounds' 'sample PearsonSample' 'mean MeanTail' 'sampling SamplingTheorem' 'moments NormalMoments' 'gaussian GaussianBound' 'envelope ExpEnvelope' 'chernoff RowChernoff' 'raw GaussianChernoff' 'marginal MarginalTheorem'; do
  read -r part name <<< "$pair"
  if [[ $# == 0 || ${1:-} == "$part" || (${1:-} == sampling && ($part == sample || $part == mean)) || (${1:-} == gaussian && $part != bounds) ]]; then
    if ! cmp -s "$here/$name.lean" "$out/$name.lean" || [[ "$out/$name.lean" -nt "$out/$name.olean" ]]; then
      cp "$here/$name.lean" "$out/$name.lean"
      "$lean" -j 1 -DautoImplicit=false -R "$out" -o "$out/$name.olean" "$out/$name.lean"
    fi
  fi
done
if [[ $# == 0 ]]; then
  cat > "$out/Audit.lean" <<'EOF'
import MarginalTheorem
import PearsonBounds
#print axioms PearsonSample.marginal_normal_exponential
#print axioms PearsonSample.marginal_normal_chebyshev
#print axioms PearsonBounds.gram_angle_interval
#print axioms PearsonBounds.simultaneous_from_planes
EOF
  "$lean" -j 1 -DautoImplicit=false -R "$out" "$out/Audit.lean"
fi
