#!/usr/bin/env bash
set -euo pipefail
suite=${NAUTY_BIN:-/tmp/lts-dec11-nauty-293/nauty2_9_3}
for n in 9 10 11; do
    m=$((n+5))
    "$suite/geng" -C "$n" "$n:$m" | "$suite/multig" -u "-e$m"
done
