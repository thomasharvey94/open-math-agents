#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
build=/tmp/lts-dec11-nauty-293
archive=${NAUTY_ARCHIVE:-$here/../dec11-reliability-dependencies/nauty2_9_3.tar.gz}
echo "9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b  $archive" | sha256sum -c -
mkdir -p "$build"
tar -xzf "$archive" -C "$build"
cd "$build/nauty2_9_3"
./configure > "$build/config.log"
make -j1 geng multig > "$build/make.log"
./geng -help 2>&1 | head -22
./multig -help 2>&1 | head -40
