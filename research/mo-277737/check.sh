#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
project="${OMA_FC:-/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project}"
cd "$project"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$here"
exec lean -j 1 SingularWave.lean
