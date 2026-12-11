#!/usr/bin/env bash
# Core certificates for m>=15. Run in a checkout with NetworkX, Python 3.10+
# and g++ supporting C++17, unsigned __int128 and undefined-behavior checks.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
export LC_ALL=C
export PYTHONUTF8=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 "$root/dec11-petersen-density/certify.py"
python3 "$root/dec11-petersen-adjacent/independent.py"
python3 "$root/dec11-petersen-other/certificate.py"
python3 "$root/dec11-petersen-other/strict.py"
python3 "$root/dec11-petersen-residues/radial.py" --taylor-only
python3 "$root/dec11-petersen-density/kernel_ties.py"
python3 "$root/dec11-petersen-density/audit_frontier.py"
python3 "$root/dec11-other-residues/residues.py" --tail
python3 "$root/dec11-other-residues/jobs.py"
python3 "$root/dec11-petersen-finite/jobs.py"
for name in dec11-other-residues dec11-petersen-finite; do
    source=finite.cpp
    keysize=5
    expected=458
    if [ "$name" = dec11-petersen-finite ]; then
        source=check.cpp
        keysize=4
        expected=160
    fi
    g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined \
        "$root/$name/$source" -o "$tmp/$name"
    "$tmp/$name" < "$root/$name/jobs.txt" > "$tmp/$name.log"
    python3 - "$root/$name/jobs.txt" "$tmp/$name.log" "$keysize" "$expected" <<'PY'
from pathlib import Path
import sys
jobs,results = [[list(map(int,line.split())) for line in Path(path).read_text().splitlines()]
                for path in sys.argv[1:3]]
keysize,expected = map(int,sys.argv[3:])
assert len(results) == len(jobs) == expected
assert len({tuple(row[:keysize]) for row in jobs}) == expected
for job,result in zip(jobs,results):
    assert len(result) == keysize + 3
    assert result[:keysize] == job[:keysize] and result[keysize] == 1
print(f'{expected} jobs verified, {sum(r[-2] for r in results):,} nodes visited.')
PY
done
