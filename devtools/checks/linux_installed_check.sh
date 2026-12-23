set -eu
bin=$1
fixtures=$2
mode=$3
unset PYTHONPATH
first=$(sed -n '/^N = int(/,/^)/p' "$fixtures/runtime/comma_decimal_source_cases.py" | tr -cd '0-9')
test -n "$first"
for scope in compressed clock value seed20; do
 printf '{"mode":"%s","first_wrap_index":"%s","scope":"%s"}\n' "$mode" "$first" "$scope" | NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX=1 NUMBER_COMPILER_ENABLE_NATIVE_COMMA=1 NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC=1 "$bin/python" -I "$fixtures/runtime/comma_powered_clock_installed_fixture.py"
done
"$bin/python" -I "$fixtures/runtime/collatz_tile_installed_fixture.py"
echo "Passed $mode Collatz tile and budget checks"
"$bin/python" -I "$fixtures/reversal/installed_exact_seeds_fixture.py" "$mode"
test "$("$bin/number-compiler" 2rev10 --seed 1/7 --nth 2)" = '37/65'
"$bin/number-compiler" comma --entry-cut 1,7,900,-41 --entry-band 893,16 --info metrics --format json > "$mode-entry.json"
test -s "$mode-entry.json"
echo "Passed $mode rational and Entry CLI checks"
if test -f "$fixtures/reversal/installed_zero_strip_owner_fixture.py"; then
 for factor in 2 5; do
  for enable in 0 1; do
   packet=$(NUMBER_COMPILER_ENABLE_ZERO_STRIP=$enable "$bin/python" -I "$fixtures/reversal/installed_zero_strip_owner_fixture.py" "$mode" "$factor" "$enable")
   echo "$packet"
   expected=$(NUMBER_COMPILER_ENABLE_ZERO_STRIP=$enable "$bin/number-compiler" "${factor}rev10" --seed 19673482 --nth 512)
   test -n "$expected"
   if test "$mode" = native; then
    echo "$packet" | grep -Fq "\"value\": \"$expected\""
   fi
   echo "$expected" > "$mode-$factor-$enable.band"
   if test "$enable" = 1; then cmp "$mode-$factor-0.band" "$mode-$factor-1.band"; fi
  done
 done
 echo "Passed $mode zero-strip selected geometry, refusal and default CLI checks"
fi
if test -f "$fixtures/reversal/staircase_installed_fixture.py"; then
 "$bin/python" -I "$fixtures/reversal/staircase_installed_fixture.py" "$mode"
fi
if test -f "$fixtures/reversal/installed_seed196_rail_fixture.py"; then
 for row in "196 3005 150" "196 3016 1354" "89 3006 150" "89 3017 1354"; do
  set -- $row
  seed=$1; tick=$2; pos=$3
  set -- 2rev10 --seed "$seed" --nth "$tick" --max-state-bits 32768 --no-value --info spatial.digit-band --spatial-band-start "$pos" --spatial-band-count 1 --format json
  hit=$(NUMBER_COMPILER_ENABLE_SEED196_RAIL=1 "$bin/python" -I "$fixtures/reversal/installed_seed196_rail_fixture.py" "$@")
  exact=$(NUMBER_COMPILER_ENABLE_SEED196_RAIL=0 "$bin/number-compiler" "$@")
  test "$hit" = "$exact"
  echo "$mode Seed $seed tick $tick certified hit equals exact: $hit"
 done
fi
