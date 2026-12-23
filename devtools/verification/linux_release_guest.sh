#!/bin/sh
# Run only inside the fenced, offline validation guest.
set -eu
export PIP_NO_INDEX=1 PIP_FIND_LINKS=/deps PIP_DISABLE_PIP_VERSION_CHECK=1
uname -s > /evidence/system.txt
uname -m > /evidence/architecture.txt
python -V > /evidence/python-version.txt
cp -R /source /tmp/source
cd /tmp/source
test "$(git rev-parse HEAD)" = "$1"
test -z "$(git status --porcelain=v1 --untracked-files=all)"
PYTHONPATH=src python -m devtools.checks.proof_source_policy
PYTHONPATH=src python -m devtools.verification.check_seed196_cut5631
for mode in native pure; do
  cp -R /tmp/source "/tmp/$mode"
  cd "/tmp/$mode"
  flag=0
  if test "$mode" = native; then flag=1; fi
  export NUMBER_COMPILER_BUILD_NATIVE_REVERSE=$flag NUMBER_COMPILER_BUILD_REFLECTED_MULTIPLY=$flag NUMBER_COMPILER_BUILD_CF_CONTINUANT=$flag NUMBER_COMPILER_BUILD_NATIVE_COMMA=$flag NUMBER_COMPILER_BUILD_COLLATZ_CARRY=$flag NUMBER_COMPILER_BUILD_NATIVE_PRIME=$flag NUMBER_COMPILER_BUILD_NATIVE_POWER_QUOTIENT=$flag
  python -m pip wheel --no-deps --wheel-dir "/evidence/$mode" .
  python -m venv "/tmp/venv-$mode"
  "/tmp/venv-$mode/bin/python" -m pip install --no-deps /evidence/"$mode"/*.whl
  cd /evidence
  sh /source/devtools/verification/linux_installed_check.sh "/tmp/venv-$mode/bin" /tmp/source/tests/validation "$mode"
  NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT=1 "/tmp/venv-$mode/bin/python" -I /source/devtools/verification/linux_native_inventory.py "$mode" > "$mode-inventory.json"
done
