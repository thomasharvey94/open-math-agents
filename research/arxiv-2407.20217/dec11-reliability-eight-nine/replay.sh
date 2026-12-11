#!/usr/bin/env bash
set -euo pipefail
case "${1:-}" in 8|9) ;; *) echo 'Usage: bash replay.sh 8|9' >&2; exit 2 ;; esac
here=$(cd "$(dirname "$0")" && pwd)
tempdir=$(mktemp -d)
trap 'rm -f "$tempdir/counter"; rmdir "$tempdir"' EXIT
g++ -std=c++20 -O3 "$here/coefficients.cpp" -o "$tempdir/counter"
python3 "$here/verify.py" "$1" "$tempdir/counter"
