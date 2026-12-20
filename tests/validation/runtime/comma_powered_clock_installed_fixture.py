"""Installed-wheel parity and no-replay controls for Comma's public clock.

No saved fourteen-packet clock snapshot set was found. The fixture builds
fourteen independent flag-off CLI oracle packets from checked indices and
fork neighborhoods, then poisons both old clock builders on admitted queries.
"""

from __future__ import annotations

import hashlib
import json
import os
import sys
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from fractions import Fraction
from io import StringIO
from time import perf_counter_ns
from unittest.mock import patch

from number_compiler.api.cli import main as cli_main
from number_compiler.arithmetic.contracts.input_validation import (
    string_keyed_mapping,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.process_cache import (
    ProcessCache,
    clear_process_cache,
    temporary_process_cache,
)
from number_compiler.sequences.comma import (
    indexed_source_cycle,
    rankfree_query_owner,
    source_clock_observation,
    source_initial_action,
    weighted_index_locator,
)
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
    powered: bool | None,
    poison_legacy: bool = False,
    shared_cache: bool = False,
) -> dict[str, object]:
    output = StringIO()
    errors = StringIO()
    with (
        patch.dict(os.environ),
        redirect_stdout(output),
        redirect_stderr(errors),
    ):
        flag = "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX"
        if powered is None:
            os.environ.pop(flag, None)
        else:
            os.environ[flag] = "1" if powered else "0"
        try:
            if poison_legacy:
                with (
                    patch.object(
                        indexed_source_cycle,
                        "source20_cycle_cut_from_blocks",
                        side_effect=AssertionError("legacy source-clock visitor"),
                    ),
                    patch.object(
                        source_clock_observation,
                        "read_legacy_clock",
                        side_effect=AssertionError("legacy clock observer"),
                    ),
                ):
                    status = cli_main(arguments, shared_cache=shared_cache)
            else:
                status = cli_main(arguments, shared_cache=shared_cache)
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


def _run_value(
    index: int,
    *,
    powered: bool | None,
    poison_legacy: bool = False,
    shared_cache: bool = False,
) -> dict[str, object]:
    return _run_arguments(
        ["a367620", "--nth", str(index), "--info", "metrics", "--format", "json"],
        powered=powered,
        poison_legacy=poison_legacy,
        shared_cache=shared_cache,
    )


def _assert_contracted_value(
    index: int, expected: dict[str, object], *, native: bool
) -> None:
    actual = _run_value(index, powered=True, poison_legacy=True)
    if _packet_without_metrics(actual) != _packet_without_metrics(expected):
        raise AssertionError(f"powered value packet changed at index {index}")
    counters = _comma_metrics(actual)
    rounds = counters.get("index_round_decodes", 0)
    if type(rounds) is not int or rounds > 1:
        raise AssertionError("powered value reopened chronological source rounds")
    phases = counters.get("crt_selected_phases", 0)
    if type(phases) is not int or phases < 1:
        raise AssertionError(
            "powered value did not issue its source-qualified CRT clock"
        )
    arcs = counters.get("weighted_native_arcs", 0)
    if type(arcs) is not int or (arcs > 0) != native:
        raise AssertionError("powered value selected the wrong weighted-arc backend")


def _run_cli(
    index: int,
    *,
    powered: bool | None,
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


def _same_owner_value(
    index: int, expected: str, *, powered: bool, native: bool
) -> dict[str, int]:
    clear_process_cache()
    with ExitStack() as stack:
        stack.enter_context(
            patch.dict(
                os.environ,
                {"NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "1" if powered else "0"},
            )
        )
        if powered:
            for module, name in (
                (indexed_source_cycle, "source20_cycle_cut_from_blocks"),
                (source_clock_observation, "read_legacy_clock"),
            ):
                stack.enter_context(
                    patch.object(module, name, side_effect=AssertionError(name))
                )
        started = perf_counter_ns()
        owner = rankfree_query_owner.RankFreeCommaTerm(index, shared_cache=False)
        initialized = perf_counter_ns()
        try:
            first = owner.resolve_index()
            rendered = str(first)
            cold_done = perf_counter_ns()
            counters = dict(owner.ledger.counters)
            second = owner.resolve_index()
            warm_rendered = str(second)
            warm_done = perf_counter_ns()
            if rendered != expected or warm_rendered != expected:
                raise AssertionError("same-owner value differs from the legacy packet")
            for key in (
                "comma_crt_selected_phases",
                "comma_index_round_decodes",
                "comma_weighted_native_arcs",
            ):
                if owner.ledger.counters.get(key, 0) != counters.get(key, 0):
                    raise AssertionError(f"same-owner value reacquired {key}")
            rounds = counters.get("comma_index_round_decodes", 0)
            if powered and (
                rounds > 1 or counters.get("comma_crt_selected_phases", 0) < 1
            ):
                raise AssertionError("same-owner value did not use the bounded clock")
            arcs = counters.get("comma_weighted_native_arcs", 0)
            if powered and (arcs > 0) != native:
                raise AssertionError(
                    "same-owner value selected the wrong native backend"
                )
            timings = {
                "initialization_ns": initialized - started,
                "cold_with_render_ns": cold_done - initialized,
                "warm_with_render_ns": warm_done - cold_done,
                "source_work": counters.get("comma_work", 0),
                "round_decodes": rounds,
                "native_arcs": arcs,
            }
        finally:
            owner.close()
        if owner.ledger.nodes or owner.ledger.entries:
            raise AssertionError(
                "same-owner Comma value leaked its source reservations"
            )
    return timings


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


def _entry_origin() -> tuple[Fraction, Fraction, Fraction]:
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
            return first, scale, constant
    finally:
        store.close()


def _second_wrap_index() -> int:
    first, scale, constant = _entry_origin()
    second = first + scale * 10**1853 + constant
    if second.denominator != 1:
        raise AssertionError("second-wrap absolute source index is not integral")
    return second.numerator + 1230


def _run_compressed_checks(first_wrap: int) -> list[int]:
    """Exercise compressed addresses independently of literal clock admission."""
    from number_compiler.arithmetic.automata.slp import SLPArena

    first, scale, constant = _entry_origin()
    assert first == first_wrap
    peaks: list[int] = []
    index = first
    for wrap in range(4):
        exponent = 929 + 924 * wrap
        if wrap:
            index += scale * 10**exponent + constant
        assert index.denominator == 1
        arena = SLPArena()
        root = arena.word(tuple(map(int, reversed(str(index.numerator + 1230)))))
        owner = rankfree_query_owner.RankFreeCommaTerm.from_index_grammar(
            arena, root, shared_cache=False
        )
        try:
            expected = 10**exponent + 3 + 46 * 1230
            for start in (0, exponent - 7):
                assert owner.read_digit_band(start, 16) == tuple(
                    expected // 10**i % 10 for i in range(start, start + 16)
                )
            assert owner.ledger.counters["comma_index_round_decodes"] == 1
            assert owner.ledger.counters["comma_crt_selected_phases"] == 1
            assert owner.ledger.peak_nodes <= 131_072
            peaks.append(owner.ledger.peak_nodes)
        finally:
            owner.close()
        assert owner.ledger.nodes == owner.ledger.entries == 0
    return peaks


def _run_value_checks(first_wrap: int, *, native: bool) -> dict[str, object]:
    # Independent flag-off packets cover the exact admission boundary and
    # both wrap coordinates. The large decimal address also has a retained
    # digest so this comparison cannot silently bless an identical bad route.
    plain_origin = 412_987_860
    prior = _run_value(plain_origin - 1, powered=False)
    prior_powered = _run_value(plain_origin - 1, powered=True)
    if _packet_without_metrics(prior) != _packet_without_metrics(prior_powered):
        raise AssertionError("powered admission changed the pre-origin value")

    value_indices = (
        plain_origin,
        plain_origin + 1,
        10**900,
        first_wrap + 1230,
        _second_wrap_index(),
    )
    large_expected = ""
    for index in value_indices:
        clear_process_cache()
        expected = _run_value(index, powered=False)
        value = expected.get("value")
        if index == 10**900:
            if not isinstance(value, str) or hashlib.sha256(
                value.encode("ascii")
            ).hexdigest() != (
                "1229914df75c655e9b2b86a771616bee4900d4683d1b99e016e28405f37387e7"
            ):
                raise AssertionError("independent large-index value digest changed")
            large_expected = value
        clear_process_cache()
        _assert_contracted_value(index, expected, native=native)

    baseline = _same_owner_value(10**900, large_expected, powered=False, native=native)
    candidate = _same_owner_value(10**900, large_expected, powered=True, native=native)
    return {
        "poisoned_value_count": len(value_indices),
        "weighted_arc_backend": "native" if native else "pure",
        "same_owner_baseline": baseline,
        "same_owner_candidate": candidate,
    }


def _run_seed20_port_order_checks(*, native: bool) -> dict[str, object]:
    """Reuse a relative clock path without moving the selected live port."""
    origin = weighted_index_locator.ORIGIN_INDEX
    points: dict[int, tuple[tuple[int, str], ...]] = {}
    for exponent, relative_entry, fork_index, selected in (
        (12, 20_119_111_317, 143_710_993_552, 0),
        (
            78,
            19_228_841_942_189_504_100_256_233_058_722_384_196_235_655_626_915_984_332_110_185_862_932_271_844_914,
            142_407_736_316_736_052_559_848_170_911_529_802_221_044_984_784_071_228_443_876_036_759_218_363_727_149,
            1,
        ),
    ):
        entry_index = origin + relative_entry
        scale = 10**exponent
        window, remainder = divmod(556_877 * scale + 2_050_000, 4_520_880)
        if remainder:
            raise AssertionError("Seed-20 Entry-to-fork duration is not integral")
        if fork_index - entry_index != window or entry_index <= origin:
            raise AssertionError("Seed-20 relative Entry clock changed")
        children = (7 * scale - 1, 7 * scale)
        fork_value = 7 * scale - 37
        selected_child = children[selected]
        selected_successor = 7 * scale + 96 if selected == 0 else 7 * scale + 7
        points[exponent] = (
            (entry_index, str(scale + 70)),
            (fork_index, str(fork_value)),
            (fork_index + 1, str(selected_child)),
            (fork_index + 2, str(selected_successor)),
            (entry_index - 1, str(scale - 21)),
        )

    checked = 0
    bank_summaries: list[dict[str, object]] = []
    all_orders_reused = True
    for insertion_order in ((12, 78), (78, 12)):
        bank = ProcessCache()
        cross_exponent_prefix_hit = False
        cross_exponent_prefix_avoided = 0
        native_arcs_seen = False
        observed: list[dict[str, object]] = []
        try:
            with temporary_process_cache(bank):
                for exponent in insertion_order:
                    for point_index, (index, expected) in enumerate(points[exponent]):
                        packet = _run_arguments(
                            [
                                "a367620",
                                "--nth",
                                str(index),
                                "--info",
                                "temporal.clock",
                                "--info",
                                "metrics",
                                "--format",
                                "json",
                            ],
                            powered=True,
                            poison_legacy=True,
                            shared_cache=True,
                        )
                        if packet.get("value") != expected:
                            raise AssertionError(
                                "Seed-20 powered port changed at exponent "
                                f"{exponent}, index {index}"
                            )
                        info = string_keyed_mapping(packet.get("info"))
                        clock_info = (
                            None
                            if info is None
                            else string_keyed_mapping(info.get("temporal.clock"))
                        )
                        clock_value = (
                            None
                            if clock_info is None
                            else string_keyed_mapping(clock_info.get("value"))
                        )
                        if (
                            clock_value is None
                            or clock_value.get("represented_transitions") != index - 1
                        ):
                            raise AssertionError(
                                "Seed-20 temporal clock did not represent its exact index"
                            )
                        counters = _comma_metrics(packet)
                        phases = counters.get("crt_selected_phases", 0)
                        arcs = counters.get("weighted_native_arcs", 0)
                        prefix_hits = counters.get("crt_ordered_prefix_cache_hits", 0)
                        prefix_avoided = counters.get(
                            "crt_ordered_prefix_arc_compositions_avoided", 0
                        )
                        if type(phases) is not int or phases < 1:
                            raise AssertionError(
                                "Seed-20 request did not use its source phase"
                            )
                        if type(arcs) is not int or arcs < 0 or (not native and arcs):
                            raise AssertionError(
                                "Seed-20 request selected the wrong arc backend"
                            )
                        native_arcs_seen |= arcs > 0
                        if type(prefix_hits) is not int or prefix_hits < 0:
                            raise AssertionError(
                                "ordered prefix cache returned an invalid hit count"
                            )
                        if type(prefix_avoided) is not int or prefix_avoided < 0:
                            raise AssertionError(
                                "ordered prefix cache returned invalid avoided work"
                            )
                        if point_index == 0 and exponent != insertion_order[0]:
                            cross_exponent_prefix_hit = prefix_hits > 0
                            cross_exponent_prefix_avoided = prefix_avoided
                        observed.append(
                            {
                                "exponent": exponent,
                                "index": str(index),
                                "value": expected,
                                "ordered_prefix_cache_hits": prefix_hits,
                                "ordered_prefix_arc_compositions_avoided": (
                                    prefix_avoided
                                ),
                            }
                        )
                        checked += 1
            process_cache_hits = bank.stats().hits
            all_orders_reused &= (
                process_cache_hits > 0
                and cross_exponent_prefix_hit
                and cross_exponent_prefix_avoided > 0
                and (not native or native_arcs_seen)
            )
            bank_summaries.append(
                {
                    "insertion_order": insertion_order,
                    "process_cache_hits": process_cache_hits,
                    "cross_exponent_prefix_hit": cross_exponent_prefix_hit,
                    "cross_exponent_prefix_arc_compositions_avoided": (
                        cross_exponent_prefix_avoided
                    ),
                    "native_arcs_seen": native_arcs_seen,
                    "observed": observed,
                }
            )
        finally:
            bank.reset()
    if not all_orders_reused:
        raise AssertionError(
            "Seed-20 cache-order reuse gate failed after both exact orders: "
            + json.dumps(bank_summaries, sort_keys=True)
        )
    return {"seed20_ordered_port_checks": checked, "banks": bank_summaries}


def main() -> None:
    payload = string_keyed_mapping(json.loads(sys.stdin.read()))
    first_wrap_token = None if payload is None else payload.get("first_wrap_index")
    mode = None if payload is None else payload.get("mode")
    if not isinstance(first_wrap_token, str) or mode not in ("native", "pure"):
        raise ValueError(
            "fixture input must contain the first-wrap index and wheel mode"
        )
    first_wrap = int(first_wrap_token)
    native = mode == "native"
    if payload is not None and payload.get("scope") == "compressed":
        print(json.dumps({"peak_nodes": _run_compressed_checks(first_wrap)}))
        return
    if payload is not None and payload.get("scope") == "seed20":
        print(json.dumps(_run_seed20_port_order_checks(native=native), sort_keys=True))
        return
    if payload is not None and payload.get("scope") == "value":
        print(json.dumps(_run_value_checks(first_wrap, native=native), sort_keys=True))
        return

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
        if index in (412_987_860, 412_987_861):
            with patch.object(
                indexed_source_cycle.IndexedSourceCycle,
                "clock_rounds",
                side_effect=AssertionError("initial clock acquired future rounds"),
            ):
                default = _run_cli(index, powered=None, poison_legacy=True)
            if _packet_without_metrics(default) != _packet_without_metrics(expected):
                raise AssertionError("bounded default clock changed the public packet")
            rounds = _comma_metrics(default).get("index_round_decodes", 0)
            if type(rounds) is not int or rounds > 1:
                raise AssertionError("bounded default clock reopened source rounds")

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
    relative_powered = _run_arguments(
        relative_arguments, powered=True, poison_legacy=True
    )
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
        # The prepared graph owns ordered fork ports. The clock reader
        # must not reopen the checked source row table for a known Stop.
        cycle_decodes = counters.get("index_cycle_decodes", 0)
        if cycle_decodes is None:
            cycle_decodes = 0
        if type(cycle_decodes) is not int or cycle_decodes != 0:
            raise AssertionError("prepared Comma clock reopened the checked cycle rows")

    boundary = source_initial_action.FIRST_POST_FORK_INDEX
    admitted_indices = (
        boundary,
        boundary + 1,
        10**256,
        10**263 + 413,
        10**512 - 1,
        10**900,
        weighted_index_locator.DEEP_DEFAULT_INDEX - 1,
        weighted_index_locator.DEEP_DEFAULT_INDEX,
    )
    for index in admitted_indices:
        for receipt in (_run_value, _run_cli):
            clear_process_cache()
            expected = receipt(index, powered=False)
            clear_process_cache()
            actual = receipt(index, powered=None, poison_legacy=True)
            if _packet_without_metrics(expected) != _packet_without_metrics(actual):
                raise AssertionError("cold CRT default changed its exact result")
            counters = _comma_metrics(actual)
            expected_phases = 0 if index in (boundary, boundary + 1) else 1
            if counters.get("crt_selected_phases", 0) != expected_phases:
                raise AssertionError(
                    "cold default selected an unexpected number of source phases"
                )
            round_decodes = counters.get("index_round_decodes", 0)
            round_limit = 5 if index in (boundary, boundary + 1) else 1
            if type(round_decodes) is not int or round_decodes > round_limit:
                raise AssertionError("cold CRT default repeated checked round decoding")
            if index >= 10**256 and round_decodes != 1:
                raise AssertionError("deep cold CRT default missed its checked round")
            if _comma_metrics(expected).get("crt_selected_phases", 0):
                raise AssertionError("explicit legacy route acquired a prepared clock")

    for receipt in (_run_value, _run_cli):
        clear_process_cache()
        below = receipt(boundary - 1, powered=None)
        if _comma_metrics(below).get("crt_selected_phases", 0):
            raise AssertionError("cold default widened before the first-fork successor")

    if len(legacy_indices) != 14:
        raise AssertionError("legacy public-clock oracle lost a control")
    if "number_compiler.sequences.comma.compressed_index_source" in sys.modules:
        raise AssertionError(
            "literal Comma paths imported the compressed index machinery"
        )
    print(
        json.dumps(
            {
                "legacy_clock_packet_count": len(legacy_indices),
                "poisoned_admitted_clock_count": len(admitted_cases),
                "post_origin_offset": 1230,
                "cold_default_boundary_controls": 2 * len(admitted_indices) + 2,
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
