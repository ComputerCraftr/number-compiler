"""Check the installed moving-cut consumer against physical evolution."""

import io
import json
import sys
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

import number_compiler
from number_compiler.api.cli import main
from number_compiler.sequences.five_reverse import quotients

assert (
    Path(number_compiler.__file__).resolve().is_relative_to(Path(sys.prefix).resolve())
)
value = 196
for _ in range(2101):
    value = 5 * int(str(value)[::-1])
with patch.object(
    quotients, "physical_low_band_from_h", wraps=quotients.physical_low_band_from_h
) as owner:
    with redirect_stdout(io.StringIO()) as out:
        assert (
            main(
                [
                    "5rev10",
                    "--seed",
                    "196",
                    "--nth",
                    "2101",
                    "--no-value",
                    "--info",
                    "temporal.closed-form",
                    "--temporal-closed-form-digits",
                    "4",
                    "--format",
                    "json",
                ]
            )
            == 0
        )
    assert owner.call_count == 1
    packet = json.loads(out.getvalue())["info"]["temporal.closed-form"]
    result = packet["views"]["endpoint"]["value"]
    if packet["status"] == "available":
        assert result["physical_low_residue"] == value % 10000
        assert result["source_occurrences_materialized"] is False
    else:
        assert sys.argv[1] == "pure"
        assert packet["status"] == "unavailable"
        assert "budget" in result["reason"]

try:
    quotients.physical_low_band_from_h(196, 2101, 4, max_digit_actions=400_000)
except quotients.MovingCutBudgetExceeded:
    pass
else:
    raise AssertionError("insufficient moving-cut budget was accepted")
