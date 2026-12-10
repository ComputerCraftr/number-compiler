"""Exercise both installed Comma routes across the early cutover."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    require_integer,
)
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
)
from tests.validation.runtime.comma_early_cutover_fixture import (
    FIRST_CHECKED_SOURCE,
    FIRST_FORK,
    FIRST_GEOMETRY_BOUNDARY,
    NEXT_FORK,
    PREPARED_INDEX_BOUNDARY,
    packet_record,
)

pytestmark = pytest.mark.validation

RECEIVING_ROW_DURATION = 54_990_667_059
RECEIVING_ROW_START = NEXT_FORK + 1
RECEIVING_ROW_END = RECEIVING_ROW_START + RECEIVING_ROW_DURATION


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_early_comma_boundaries_without_legacy_visitor(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    fixture = Path(__file__).with_name("comma_early_cutover_fixture.py")
    environment = installed_environment()
    for name in (
        "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX",
        "NUMBER_COMPILER_ENABLE_NATIVE_COMMA",
        "NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC",
    ):
        environment.pop(name, None)

    indices = (
        FIRST_FORK - 1,
        FIRST_FORK,
        FIRST_CHECKED_SOURCE,
        FIRST_CHECKED_SOURCE + 1,
        RECEIVING_ROW_END - 1,
        RECEIVING_ROW_END,
        RECEIVING_ROW_END + 1,
        FIRST_GEOMETRY_BOUNDARY,
        FIRST_GEOMETRY_BOUNDARY + 1,
        NEXT_FORK - 1,
        NEXT_FORK,
        NEXT_FORK + 1,
        NEXT_FORK + 2,
        PREPARED_INDEX_BOUNDARY - 1,
        PREPARED_INDEX_BOUNDARY,
        PREPARED_INDEX_BOUNDARY + 1,
    )
    queries: list[dict[str, str | bool]] = []
    for index in indices:
        for clock in (False, True):
            for route in ("legacy", "default"):
                queries.append(
                    {
                        "mode": mode,
                        "route": route,
                        "index": str(index),
                        "clock": clock,
                        "poison": route == "default" and index >= FIRST_CHECKED_SOURCE,
                        "native_arc": False,
                    }
                )
    queries.append(
        {
            "mode": mode,
            "route": "default",
            "index": str(PREPARED_INDEX_BOUNDARY),
            "clock": True,
            "poison": True,
            "native_arc": True,
        }
    )
    completed = subprocess.run(
        fixture_command(interpreter, fixture),
        input=json.dumps({"queries": queries}),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        timeout=45,
        check=False,
    )
    assert completed.returncode == 0, completed.stderr
    parsed: object = json.loads(completed.stdout)
    assert is_object_list(parsed)
    results = [packet_record(row) for row in parsed]
    assert len(results) == len(queries)
    for position in range(0, len(results) - 1, 2):
        expected, actual = results[position : position + 2]
        query = queries[position + 1]
        assert actual["packet"] == expected["packet"], query
        counters = packet_record(actual["counters"])
        assert counters.get("weighted_native_arcs", 0) == 0
        if RECEIVING_ROW_START <= int(query["index"]) <= RECEIVING_ROW_END:
            assert counters.get("crt_selected_phases", 0) == 0
        if int(query["index"]) >= PREPARED_INDEX_BOUNDARY - 1:
            assert counters.get("crt_selected_phases", 0) == 1
            assert (
                require_integer(counters.get("index_round_decodes", 0), "round decodes")
                <= 1
            )

    # Explicitly exercise the optional native weighted arc, independently of
    # whether the default route uses that extension.
    native_counters = packet_record(results[-1]["counters"])
    arcs = require_integer(
        native_counters.get("weighted_native_arcs", 0), "native arcs"
    )
    assert (arcs > 0) == (mode == "native")

    # The installed console executable is the user-facing entry point.
    for index in (NEXT_FORK + 1, NEXT_FORK + 2, PREPARED_INDEX_BOUNDARY):
        console = subprocess.run(
            console_command(
                interpreter,
                "a367620",
                "--nth",
                str(index),
                "--info",
                "temporal.clock",
                "--info",
                "metrics",
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=environment,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        assert console.returncode == 0, console.stderr
        packet = packet_record(json.loads(console.stdout))
        info = packet_record(packet["info"])
        info.pop("metrics")
        packet["info"] = info
        position = next(
            i
            for i, query in enumerate(queries)
            if query["index"] == str(index)
            and query["clock"] is True
            and query["route"] == "default"
            and query["native_arc"] is False
        )
        assert packet == results[position]["packet"]

    refusal = subprocess.run(
        console_command(
            interpreter,
            "a367620",
            "--nth",
            str(NEXT_FORK + 1),
            "--max-comma-work",
            "50",
            "--format",
            "json",
        ),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert refusal.returncode == 2
    assert refusal.stdout == ""
    assert "comma construction exceeds --max-comma-work" in refusal.stderr
