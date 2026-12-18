#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
archive=${1:?pass the fractional certificate ZIP path}
archive=$(CDPATH= cd -- "$(dirname -- "$archive")" && pwd)/$(basename -- "$archive")
printf '%s  %s\n' '3f71f6ffbc6a9f7fcba46c9c12e8633a8f80b3bbe76a5b7dd71ed9aef50fe0dc' "$archive" | shasum -a 256 -c -
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
sh ../extract_strict_lrat.sh "$archive" "$out/lrat-check.c"
unzip -p "$archive" finite_radix_bridge.c > "$out/finite_radix_bridge.c"
"${CC:-cc}" -O2 "$out/lrat-check.c" -o "$out/lrat-check"
"${CC:-cc}" -O2 -std=c11 -Wall -Wextra -Werror "$out/finite_radix_bridge.c" -o "$out/finite-radix-bridge"
"$out/finite-radix-bridge"
"${PYTHON:-python3}" certify_stencil.py "$out"
"$out/lrat-check" "$out/stencil.cnf" "$out/stencil.lrat"
"${PYTHON:-python3}" certify_repeating.py "$out"
"$out/lrat-check" "$out/one_seventh.cnf" "$out/one_seventh.lrat"
(cd "$out" && shasum -a 256 -c -) <expected.sha256
