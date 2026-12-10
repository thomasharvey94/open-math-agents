#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
cd "${MATHLIB_PROJECT:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
out=/tmp/signal-269876-check
mkdir -p "$out/OMAStatements"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
exe="$(lake env lean --print-prefix)/bin/lean"
src="$here/statements/mo-269876.lean"
dest="$out/OMAStatements/S_mo_269876.lean"
if ! cmp -s "$src" "$dest" || [[ ! -e "${dest%.lean}.olean" ]]; then
 cp "$src" "$dest"
 "$exe" -j 1 -R "$out" -o "${dest%.lean}.olean" "$dest"
fi
if [[ -e "$here/proofs/mo-269876.lean" ]]; then
 cp "$here/proofs/mo-269876.lean" "$out/Signal.lean"
 "$exe" -j 1 -DautoImplicit=false -R "$out" -o "$out/Signal.olean" "$out/Signal.lean"
fi
