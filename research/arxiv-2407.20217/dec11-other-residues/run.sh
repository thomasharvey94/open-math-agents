#!/usr/bin/env bash
set -eu
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
exe=$(mktemp)
output=$(mktemp "$here/.finite-output.XXXXXXXX")
trap 'rm -f "$exe" "$output"' EXIT
c++ -std=c++17 -O3 "$here/finite.cpp" -o "$exe"
"$exe" < "$here/jobs.txt" > "$output"
awk 'NR==FNR { id[FNR]=$1" "$2" "$3" "$4" "$5; next }
     { if (NF!=8 || $6!=1 || id[FNR]!=$1" "$2" "$3" "$4" "$5) exit 1
       n++; nodes+=$7; cuts+=$8 }
     END { if(n!=458) exit 1; printf "%d cases, %.0f nodes, %.0f certified nodes\n",n,nodes,cuts }' \
     "$here/jobs.txt" "$output"
mv "$output" "$here/finite-output.txt"
