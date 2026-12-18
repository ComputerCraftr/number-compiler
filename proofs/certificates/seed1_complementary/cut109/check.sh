#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
source_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
archive=${1:?pass the cut109 certificate ZIP path}
archive=$(CDPATH= cd -- "$(dirname -- "$archive")" && pwd)/$(basename -- "$archive")
printf '%s  %s\n' '32c7361e3d6b7656d824e459b24cdb841e1735ff3c5365146a38dcaef9af2423' "$archive" | shasum -a 256 -c -
output_dir=$(mktemp -d)
trap 'rm -r "$output_dir"' EXIT HUP INT TERM
unzip -p "$archive" guard.py > "$output_dir/guard.py"
unzip -p "$archive" certificate.py > "$output_dir/certificate.py"
sh "$source_dir/../../extract_strict_lrat.sh" "$archive" "$output_dir/lrat-check.c"
"${CC:-cc}" -O2 "$output_dir/lrat-check.c" -o "$output_dir/lrat-check"
cd "$output_dir"
# The pinned exporter hard-coded 80 only in the index header.
sed "s/'cut':80/'cut':CUT/" certificate.py > regenerate.py
"${PYTHON:-python3}" regenerate.py
"${PYTHON:-python3}" -c 'import json; from guard import CUT; assert json.load(open("index.json"))["cut"] == CUT == 109'
printf '%s\n' \
  '560e7706919169a8f6adccded01506781530a0bbb9dccd45b758f5c937aef776  cut109.cnf' \
  'c4f6cb42b0964ca9897e6b85e1f5de9ca22841926315c62fb24250a27ed2f24b  cut109.lrat' | shasum -a 256 -c -
./lrat-check cut109.cnf cut109.lrat
