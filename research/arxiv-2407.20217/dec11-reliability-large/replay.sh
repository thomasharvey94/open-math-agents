#!/usr/bin/env bash
set -euo pipefail
case "${1:-}" in 9|10|11) ;; *) echo 'Usage: bash replay.sh 9|10|11' >&2; exit 2 ;; esac
here=$(cd "$(dirname "$0")" && pwd)
suite=${NAUTY_BIN:-/tmp/lts-dec11-nauty-293/nauty2_9_3}
tmpdir=$(mktemp -d)
trap 'rm -f "$tmpdir/reference" "$tmpdir/counter"; rmdir "$tmpdir"' EXIT
g++ -std=c++20 -O3 "$here/check.cpp" -o "$tmpdir/counter"
python3 "$here/reference.py" "$1" > "$tmpdir/reference"
m=$(($1+5))
"$suite/geng" -C "$1" "$1:$m" | "$suite/multig" -G "-e$m" | "$tmpdir/counter" "$tmpdir/reference"
