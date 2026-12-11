#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
exe=$(mktemp)
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined "$here/check.cpp" -o "$exe"
"$exe" < "$here/jobs.txt"
