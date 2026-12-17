#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
source_dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
archive=${1:?pass the seed196 certificate ZIP path}
archive=$(CDPATH= cd -- "$(dirname -- "$archive")" && pwd)/$(basename -- "$archive")
printf '%s  %s\n' 'a97314a8c80d844ed334d1181d61f535419ff1be54cef6099b311a7ad805871e' "$archive" | shasum -a 256 -c -
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
cp "$source_dir"/*.py "$scratch"/
unzip -p "$archive" replay.c > "$scratch/replay.c"
cd "$scratch"
${CC:-cc} -std=c11 -O3 -Wall -Wextra -Werror replay.c -o replay
./replay > replay.bin 2> actual.txt
"${PYTHON:-python3}" compare_annulus.py >> actual.txt
"${PYTHON:-python3}" certify_fork.py >> actual.txt
cmp actual.txt "$source_dir/final-receipt.txt"
cat actual.txt
