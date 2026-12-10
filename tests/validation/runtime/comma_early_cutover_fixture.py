"""Installed Comma fork and early-dispatch checks.

The first fork's four values come from the independent finite raw child-rule
oracle. The later fork's parent and ordered children are also pinned in the
existing source-cycle fixture. The preceding value is checked by applying
the literal child rule to its independently derived predecessor.
"""

from __future__ import annotations

import json
import os
import sys
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from time import perf_counter_ns
from unittest.mock import patch

import number_compiler
from number_compiler.api.cli import main
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)
from number_compiler.kernels import native_comma_decimal_module
from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.sequences.comma import (
    indexed_source_cycle,
    source_clock_cache,
    source_clock_observation,
    source_cycle_store,
    weighted_index_locator,
)

FIRST_FORK = 412_987_859
FIRST_CHECKED_SOURCE = FIRST_FORK + 1
FIRST_GEOMETRY_BOUNDARY = 1_221_068_668
NEXT_FORK = 143_710_993_552
PREPARED_INDEX_BOUNDARY = 10**256

# The first four pairs were independently generated from the raw child rule.
PINNED_VALUES = {
    FIRST_FORK - 1: "19999999847",
    FIRST_FORK: "19999999918",
    FIRST_FORK + 1: "19999999999",
    FIRST_FORK + 2: "20000000091",
    NEXT_FORK - 1: "6999999999887",
    NEXT_FORK: "6999999999963",
    NEXT_FORK + 1: "6999999999999",
    NEXT_FORK + 2: "7000000000096",
}


def _literal_child(source: int, successor: int) -> bool:
    return successor == source + 10 * (source % 10) + int(str(successor)[0])


def _check_pinned_edges() -> None:
    for first in (
        FIRST_FORK - 1,
        FIRST_FORK,
        FIRST_FORK + 1,
        NEXT_FORK - 1,
        NEXT_FORK,
        NEXT_FORK + 1,
    ):
        if not _literal_child(int(PINNED_VALUES[first]), int(PINNED_VALUES[first + 1])):
            raise AssertionError("pinned Comma fork values violate the child rule")


def packet_record(value: object) -> dict[str, object]:
    record = string_keyed_mapping(value)
    if record is None:
        raise AssertionError("Comma CLI returned a non-object packet")
    return dict(record)


def _comma_counters(packet: dict[str, object]) -> dict[str, object]:
    info = packet_record(packet["info"])
    metrics = packet_record(info["metrics"])
    execution = packet_record(metrics["execution_metrics"])
    return packet_record(execution["comma"])


def run_query(request: dict[str, object]) -> dict[str, object]:
    clear_process_cache()
    mode = request["mode"]
    route = request["route"]
    index = int(str(request["index"]))
    include_clock = request["clock"]
    poison = request["poison"]
    native_arc = request["native_arc"]
    if mode not in ("native", "pure") or route not in ("legacy", "default"):
        raise ValueError("unknown Comma wheel or route")
    if not all(
        isinstance(value, bool) for value in (include_clock, poison, native_arc)
    ):
        raise ValueError("Comma fixture requires explicit Boolean options")
    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise AssertionError("Comma fixture did not import the installed wheel")
    if (native_comma_decimal_module() is not None) != (mode == "native"):
        raise AssertionError("Comma fixture loaded the wrong wheel backend")

    output = StringIO()
    errors = StringIO()
    arguments = ["a367620", "--nth", str(index), "--info", "metrics"]
    if include_clock:
        arguments.extend(("--info", "temporal.clock"))
    arguments.extend(("--format", "json"))
    with ExitStack() as stack:
        stack.enter_context(patch.dict(os.environ, clear=False))
        os.environ.pop("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", None)
        os.environ.pop("NUMBER_COMPILER_ENABLE_NATIVE_COMMA", None)
        os.environ.pop("NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC", None)
        if native_arc:
            os.environ["NUMBER_COMPILER_ENABLE_NATIVE_COMMA"] = "1"
            os.environ["NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC"] = "1"
        if route == "legacy":
            os.environ["NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX"] = "0"
        if poison:
            for module, name in (
                (weighted_index_locator, "build_weighted_clock"),
                (indexed_source_cycle, "source20_cycle_cut_from_blocks"),
                (indexed_source_cycle, "parse_source_cycle_candidate"),
                (source_cycle_store, "decode_source_cycle_release"),
                (source_cycle_store, "load_registered_source_cycle"),
                (source_clock_observation, "read_legacy_clock"),
                (source_clock_cache, "_fold"),
            ):
                stack.enter_context(
                    patch.object(module, name, side_effect=AssertionError(name))
                )
        stack.enter_context(redirect_stdout(output))
        stack.enter_context(redirect_stderr(errors))
        start = perf_counter_ns()
        status = main(arguments, shared_cache=False)
        elapsed = perf_counter_ns() - start
    if status:
        raise AssertionError(f"Comma CLI refused index {index}: {errors.getvalue()}")
    packet = packet_record(json.loads(output.getvalue()))
    expected = PINNED_VALUES.get(index)
    if expected is not None and packet["value"] != expected:
        raise AssertionError(f"Comma value differs from independent index {index}")
    counters = _comma_counters(packet)
    info = packet_record(packet["info"])
    if include_clock:
        clock = packet_record(packet_record(info["temporal.clock"])["value"])
        if clock["represented_transitions"] != index - 1:
            raise AssertionError("Comma clock changed represented transitions")
        if FIRST_CHECKED_SOURCE <= index <= NEXT_FORK:
            expected_clock = {
                "writer_source": 19_999_999_999,
                "writer_first_stop": 6_999_999_999_963,
                "writer_stop_steps": 143_298_005_692,
                "writer_cut_steps": index - FIRST_CHECKED_SOURCE,
                "writer_elapsed_decades": 2,
                "writer_stop_exponent": 12,
                "writer_fork_digit": 7,
            }
            if any(clock.get(key) != value for key, value in expected_clock.items()):
                raise AssertionError("Comma clock changed the checked physical fork")
    info.pop("metrics")
    packet["info"] = info
    return {"packet": packet, "counters": counters, "elapsed_ns": elapsed}


def main_fixture() -> None:
    _check_pinned_edges()
    payload = packet_record(json.load(sys.stdin))
    queries = payload.get("queries")
    if not is_object_list_instance(queries):
        raise ValueError("Comma fixture needs an ordered query list")
    print(json.dumps([run_query(packet_record(query)) for query in queries]))


if __name__ == "__main__":
    main_fixture()
