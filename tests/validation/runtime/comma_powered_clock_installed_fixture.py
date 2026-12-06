"""Installed-wheel parity and no-replay controls for Comma's public clock.

No saved fourteen-packet clock snapshot set was found. The fixture builds
fourteen independent flag-off CLI oracle packets from checked indices and
fork neighborhoods, then poisons both old clock builders on admitted queries.
"""

from __future__ import annotations

import json
import os
import sys
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
from io import StringIO
from unittest.mock import patch

from number_compiler.api.cli import main as cli_main
from number_compiler.arithmetic.contracts.input_validation import (
    string_keyed_mapping,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.sequences.comma import indexed_source_cycle, weighted_index_locator
from number_compiler.sequences.comma.cycle_entry_readout import ScaledEntryOffset
from number_compiler.sequences.comma.source_cycle_store import SourceCycleStore


def _ignore(_amount: int) -> None:
    pass


def _packet_without_metrics(packet: dict[str, object]) -> dict[str, object]:
    result = dict(packet)
    info = string_keyed_mapping(result.get("info"))
    if info is None:
        raise AssertionError("installed Comma packet has no info object")
    without_metrics = dict(info)
    without_metrics.pop("metrics", None)
    result["info"] = without_metrics
    return result


def _run_arguments(
    arguments: list[str],
    *,
    powered: bool,
    poison_legacy: bool = False,
) -> dict[str, object]:
    output = StringIO()
    errors = StringIO()
    with (
        patch.dict(
            os.environ,
            {"NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "1" if powered else "0"},
        ),
        redirect_stdout(output),
        redirect_stderr(errors),
    ):
        try:
            if poison_legacy:
                with (
                    patch.object(
                        weighted_index_locator,
                        "build_weighted_clock",
                        side_effect=AssertionError("legacy weighted-clock builder"),
                    ),
                    patch.object(
                        indexed_source_cycle,
                        "source20_cycle_cut_from_blocks",
                        side_effect=AssertionError("legacy source-clock visitor"),
                    ),
                ):
                    status = cli_main(arguments, shared_cache=False)
            else:
                status = cli_main(arguments, shared_cache=False)
        except SystemExit as error:
            raise AssertionError(
                f"installed Comma CLI parser exited {error.code} for "
                f"{arguments!r}: {errors.getvalue()}"
            ) from error
    if status != 0:
        raise AssertionError(
            f"installed Comma CLI refused {arguments!r}: {errors.getvalue()}"
        )
    parsed = string_keyed_mapping(json.loads(output.getvalue()))
    if parsed is None:
        raise AssertionError("installed Comma CLI returned a non-object packet")
    return dict(parsed)


def _run_cli(
    index: int,
    *,
    powered: bool,
    poison_legacy: bool = False,
    no_value: bool = False,
) -> dict[str, object]:
    arguments = [
        "a367620",
        "--nth",
        str(index),
        "--info",
        "temporal.clock",
        "--info",
        "metrics",
        "--info",
        "safety.certificate",
        "--format",
        "json",
    ]
    if no_value:
        arguments.append("--no-value")
    return _run_arguments(arguments, powered=powered, poison_legacy=poison_legacy)


def _comma_metrics(packet: dict[str, object]) -> dict[str, object]:
    info = string_keyed_mapping(packet.get("info"))
    if info is None:
        raise AssertionError("installed Comma packet has no info object")
    metrics = string_keyed_mapping(info.get("metrics"))
    if metrics is None:
        raise AssertionError("installed Comma packet has no metrics object")
    execution = string_keyed_mapping(metrics.get("execution_metrics"))
    if execution is None:
        raise AssertionError("installed Comma packet has no execution metrics")
    comma = string_keyed_mapping(execution.get("comma"))
    if comma is None:
        raise AssertionError("installed Comma packet has no Comma counters")
    return dict(comma)


def _certificate(packet: dict[str, object]) -> dict[str, object]:
    info = string_keyed_mapping(packet.get("info"))
    if info is None:
        raise AssertionError("installed Comma packet has no info object")
    value = string_keyed_mapping(info.get("safety.certificate"))
    if value is None:
        raise AssertionError("installed Comma packet has no proof receipt")
    if (
        value.get("proof_session_id") != "Comma_Source_Cycle_Release"
        or value.get("proof_theorem_id")
        != "Comma_Source_Cycle_Release.comma_source_cycle_release_checked"
        or value.get("isabelle_instance_checked") is not True
    ):
        raise AssertionError("installed Comma proof receipt changed")
    return dict(value)


def _second_wrap_index() -> int:
    store = SourceCycleStore(ResourceLedger(), shared_cache=False)
    try:
        # The expected coordinate comes from the existing relative Entry
        # receipt, never from the new CRT producer under test.
        with patch.dict(
            os.environ, {"NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "0"}
        ):
            lease = store.load_registered(charge_work=_ignore)
            cut = lease.cycle_entry_cut(
                1,
                ScaledEntryOffset(0, 0, 0),
                charge_work=_ignore,
                charge_bits=_ignore,
            )
            if cut is None:
                raise AssertionError("certified second-wrap Entry was refused")
            receipt = cut.clock_receipt(charge_work=_ignore, charge_bits=_ignore)
            if len(receipt) != 5:
                raise AssertionError("second-wrap Entry has no affine clock receipt")
            base, exponent, _sector, scale, constant = receipt
            if exponent != 929:
                raise AssertionError("Entry clock origin exponent changed")
            first = Fraction(
                base.numerator_scale * 10**exponent + base.numerator_offset,
                base.denominator,
            )
            second = first + scale * 10**1853 + constant
            if second.denominator != 1:
                raise AssertionError(
                    "second-wrap absolute source index is not integral"
                )
            return second.numerator + 1230
    finally:
        store.close()


def main() -> None:
    payload = string_keyed_mapping(json.loads(sys.stdin.read()))
    first_wrap_token = None if payload is None else payload.get("first_wrap_index")
    if not isinstance(first_wrap_token, str):
        raise ValueError("fixture input must contain a decimal first-wrap index")
    first_wrap = int(first_wrap_token)

    # No saved fourteen-packet snapshot was found. Generate fourteen separate
    # flag-off CLI packets from the seven retained clock controls, the second
    # and third fork neighborhoods, and one long post-origin input.
    legacy_indices = (
        20_000,
        412_987_859,
        412_987_860,
        412_987_861,
        first_wrap - 1,
        first_wrap,
        first_wrap + 1,
        143_710_993_552,
        143_710_993_553,
        143_710_993_554,
        416_092_964_958,
        416_092_964_959,
        416_092_964_960,
        10**20,
    )
    for index in legacy_indices:
        clear_process_cache()
        expected = _run_cli(index, powered=False)
        actual = _run_cli(index, powered=True)
        if _packet_without_metrics(expected) != _packet_without_metrics(actual):
            raise AssertionError(f"public clock packet changed at index {index}")
        _certificate(actual)

    relative_arguments = [
        "comma",
        "--entry-cut",
        "1,7,900,-41",
        "--max-output-bits",
        "7000",
        "--info",
        "metrics",
        "--format",
        "json",
    ]
    clear_process_cache()
    relative_legacy = _run_arguments(relative_arguments, powered=False)
    relative_powered = _run_arguments(relative_arguments, powered=True)
    if _packet_without_metrics(relative_legacy) != _packet_without_metrics(
        relative_powered
    ):
        raise AssertionError("powered flag changed the relative Entry result")
    if relative_powered.get("value") != str(10**1853 + 322 * 10**900 - 1858):
        raise AssertionError("relative Entry value changed under powered flag")

    # The post-origin offset is less than a full 924-digit clock period. The
    # second-wrap address comes from the independent relative Entry receipt.
    admitted_cases = (
        (412_987_860, False, "19999999999"),
        (412_987_861, True, None),
        (first_wrap + 1230, False, str(10**929 + 3 + 46 * 1230)),
        (_second_wrap_index(), False, str(10**1853 + 3 + 46 * 1230)),
    )
    for index, no_value, expected_value in admitted_cases:
        clear_process_cache()
        expected = _run_cli(index, powered=False, no_value=no_value)
        actual = _run_cli(
            index,
            powered=True,
            poison_legacy=True,
            no_value=no_value,
        )
        if _packet_without_metrics(expected) != _packet_without_metrics(actual):
            raise AssertionError(f"poisoned public clock packet changed at {index}")
        if no_value and actual.get("value") is not None:
            raise AssertionError("--no-value clock query rendered a term")
        if expected_value is not None and actual.get("value") != expected_value:
            raise AssertionError(f"clock term changed at post-origin index {index}")
        _certificate(actual)
        counters = _comma_metrics(actual)
        for key in (
            "crt_selected_phases",
            "crt_graph_action_bindings",
            "crt_clock_observations",
        ):
            count = counters.get(key)
            if type(count) is not int or count < 1:
                raise AssertionError(f"new Comma clock route did not report {key}")
        round_decodes = counters.get("index_round_decodes")
        if round_decodes is None:
            round_decodes = 0
        if type(round_decodes) is not int or round_decodes > 1:
            raise AssertionError("new Comma clock route repeated cold round decoding")
        # One canonical 314-root cycle graph decode authenticates the action;
        # this is not a replay of all physical round recipes.
        cycle_decodes = counters.get("index_cycle_decodes", 0)
        if cycle_decodes is None:
            cycle_decodes = 0
        if type(cycle_decodes) is not int or cycle_decodes > 1:
            raise AssertionError("new Comma clock route decoded multiple cycle graphs")

    if len(legacy_indices) != 14:
        raise AssertionError("legacy public-clock oracle lost a control")
    print(
        json.dumps(
            {
                "legacy_clock_packet_count": len(legacy_indices),
                "poisoned_admitted_clock_count": len(admitted_cases),
                "post_origin_offset": 1230,
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
