#!/bin/sh
set -eu
archive=${1:?pass the certificate ZIP path}
output=${2:?pass the output C path}
legacy_sha=bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95
strict_sha=0358adaf4a1bef0f0055f1c324a3bbf46ea38d4f8a336fa6fd1f20bc20a14c86
unzip -p "$archive" lrat-check.c > "$output"
actual_sha=$(shasum -a 256 "$output" | awk '{print $1}')
if [ "$actual_sha" = "$strict_sha" ]; then
  exit 0
fi
if [ "$actual_sha" != "$legacy_sha" ]; then
  echo "unexpected lrat-check.c SHA-256: $actual_sha" >&2
  exit 1
fi
"${PYTHON:-python3}" - "$output" <<'PY'
from pathlib import Path
import sys

path = Path(sys.argv[1])
old = (
    "  if (res == CONFLICT) { return SUCCESS; }\n"
    "  if (res == FAILED  ) { return FAILED;  }\n"
)
new = (
    old
    + "  if (size == 0) return FAILED;  // Empty clause has no RAT pivot; require RUP conflict.\n\n"
)
text = path.read_text(encoding="ascii")
if text.count(old) != 1:
    raise SystemExit("failed to locate empty-clause check in lrat-check.c")
path.write_text(text.replace(old, new, 1), encoding="ascii", newline="\n")
PY
printf '%s  %s\n' "$strict_sha" "$output" | shasum -a 256 -c -
