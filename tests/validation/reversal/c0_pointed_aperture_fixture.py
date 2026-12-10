"""Check a fresh installed source-owned C0 point and its independent oracle."""

from __future__ import annotations

import json
import os
import sys
from collections.abc import Callable
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from dataclasses import asdict
from decimal import Context, Decimal, Inexact
from importlib.metadata import distribution
from io import StringIO
from typing import Protocol, cast
from unittest.mock import patch

from number_compiler.api.cli_context import QueryContext
from number_compiler.api.cli_requests import parse_request
from number_compiler.api.cli_types import QueryRequest
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse import c0_pointed_aperture
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


class PortableAperture(Protocol):
    def __call__(
        self,
        source: tuple[int, ...],
        plan: c0_pointed_aperture.C0AperturePlan,
        stop: int,
        *,
        retain_source: bool,
    ) -> tuple[bytes, int, int]: ...


def main(expect_native: bool) -> None:
    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    route = c0_pointed_aperture.c0_pointed_aperture
    observed: list[c0_pointed_aperture.C0PointedAperture] = []
    seed = 1
    args = [
        "2rev10",
        "--seed",
        str(seed),
        "--no-value",
        "--info",
        "spatial.stencil",
        "--format",
        "json",
    ]

    def observe(
        seed: int,
        generation: int,
        position: int,
        *,
        max_steps: int,
        max_state_bits: int,
        ledger: ResourceLedger,
    ) -> c0_pointed_aperture.C0PointedAperture | None:
        point = route(
            seed,
            generation,
            position,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            ledger=ledger,
        )
        if point is not None:
            observed.append(point)
        return point

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("point query opened the full term")

    # The literal oracle multiplies the complete reflected decimal value.
    # Use a local context so the CLI runs with the usual integer conversion cap.
    literal_context = Context()
    literal_context.traps[Inexact] = True
    multiplier = Decimal(2)
    wanted: dict[tuple[int, int], tuple[int, int]] = {}
    literal_sources: dict[tuple[int, int], bytes] = {}
    for source_seed in (1, 4, 168, 196):
        row = str(source_seed).encode()[::-1]
        for tick in range(9970):
            if tick in (9963, 9967, 9969):
                wanted[source_seed, tick] = (row[414] - 48, len(row))
            if tick in (9959, 9961, 9963, 9965, 9967):
                literal_sources[source_seed, tick] = bytes(digit - 48 for digit in row)
            # Doubling can add at most one digit.
            literal_context.prec = len(row) + 1
            product = literal_context.multiply(multiplier, Decimal(row.decode("ascii")))
            row = format(product, "f").encode("ascii")[::-1]

    zero_extended_seed = 10**1300
    zero_extended_168 = 168 * zero_extended_seed
    for extended, original in ((zero_extended_seed, 1), (zero_extended_168, 168)):
        for tick in (9963, 9967, 9969):
            wanted[extended, tick] = wanted[original, tick]
        for tick in (9959, 9961, 9963, 9965, 9967):
            literal_sources[extended, tick] = literal_sources[original, tick]

    for tick in (9967, 9969):
        with (
            patch.object(DoubleReverseTerm, "__init__", forbidden),
            patch.object(c0_pointed_aperture, "c0_pointed_aperture", observe),
            redirect_stdout(StringIO()) as output,
        ):
            assert (
                run(
                    [
                        *args,
                        "--nth",
                        str(tick),
                        "--max-state-bits",
                        "16384",
                        "--spatial-stencil-position",
                        "414",
                    ]
                )
                == 0
            )
        packet = json.loads(output.getvalue())["info"]["spatial.stencil"]
        assert (packet["digit"], packet["width"]) == wanted[1, tick]
    first, second = observed
    assert first.native == second.native == expect_native
    assert (first.prefix_steps, first.literal_cells, first.clipped_cells) == (
        3875,
        3752939,
        3579744,
    )
    assert second.prefix_steps == 3875 and second.clipped_cells > first.clipped_cells

    compiler = NumberCompiler(max_cached_terms=4)
    owners: list[c0_pointed_aperture.C0PointedOwner] = []
    original_acquire = c0_pointed_aperture.C0PointedOwner.acquire
    portable_original = cast(
        PortableAperture, getattr(c0_pointed_aperture, "_" + "portable")
    )
    rail_calls = 0
    portable_calls = 0

    def traced_portable(
        source: tuple[int, ...],
        plan: c0_pointed_aperture.C0AperturePlan,
        stop: int,
        *,
        retain_source: bool,
    ) -> tuple[bytes, int, int]:
        nonlocal portable_calls
        portable_calls += 1
        return portable_original(source, plan, stop, retain_source=retain_source)

    native = reflected_multiply_module()
    original_rail: (
        Callable[[bytes, int, int, int, int, int, int, int], tuple[bytes, int, int]]
        | None
    ) = None
    if expect_native:
        assert native is not None
        original_rail = cast(
            Callable[
                [bytes, int, int, int, int, int, int, int], tuple[bytes, int, int]
            ],
            native.cut_aperture_rail,
        )

    def traced_rail(
        source: bytes,
        offset: int,
        width: int,
        phase: int,
        halo: int,
        pairs: int,
        stop: int,
        cap: int,
    ) -> tuple[bytes, int, int]:
        nonlocal rail_calls
        rail_calls += 1
        assert original_rail is not None
        return original_rail(source, offset, width, phase, halo, pairs, stop, cap)

    def trace_owner(
        owner: c0_pointed_aperture.C0PointedOwner,
        demand: c0_pointed_aperture.C0PointedDemand,
        *,
        retain_source: bool = False,
        source_width: int | None = None,
    ) -> c0_pointed_aperture.C0PointedAperture | None:
        owners.append(owner)
        return original_acquire(
            owner, demand, retain_source=retain_source, source_width=source_width
        )

    def trace_rail_execution(stack: ExitStack) -> None:
        stack.enter_context(
            patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS": "1"})
        )
        stack.enter_context(
            patch.object(c0_pointed_aperture, "_portable", traced_portable)
        )
        if expect_native and native is not None:
            stack.enter_context(patch.object(native, "cut_aperture_rail", traced_rail))

    source_168_cells: int | None = None
    for source, tick, expected in (
        (1, 9967, 6),
        (1, 9969, 4),
        (4, 9967, 4),
        (168, 9967, 0),
        (196, 9963, 9),
        (196, 9969, 5),
        (zero_extended_seed, 9967, 6),
        (zero_extended_168, 9967, 0),
    ):
        query_arguments = [
            "2rev10",
            "--seed",
            str(source),
            "--nth",
            str(tick),
            "--no-value",
            "--info",
            "spatial.stencil",
            "--spatial-stencil-position",
            "414",
            "--max-state-bits",
            "16384",
            "--format",
            "json",
        ]
        request = parse_request(query_arguments)
        assert isinstance(request, QueryRequest)
        before_native, before_portable = rail_calls, portable_calls
        with ExitStack() as stack:
            trace_rail_execution(stack)
            with (
                patch.object(DoubleReverseTerm, "__init__", forbidden),
                redirect_stdout(StringIO()) as output,
            ):
                assert run(query_arguments) == 0
            cli_packet = json.loads(output.getvalue())["info"]["spatial.stencil"]
            assert (cli_packet["digit"], cli_packet["width"]) == wanted[source, tick]
            stack.enter_context(
                patch.object(c0_pointed_aperture.C0PointedOwner, "acquire", trace_owner)
            )
            for _ in range(2):
                with QueryContext(request, compiler) as context:
                    packet = context.information()["spatial.stencil"]
                    assert packet["digit"] == expected
        assert rail_calls - before_native == 2 * int(expect_native)
        assert portable_calls - before_portable == 2 * int(not expect_native)
        assert owners[-1] is owners[-2]
        assert owners[-1].ledger.counters["double_reverse_c0_point_acquisitions"] == 1
        assert owners[-1].ledger.counters["double_reverse_c0_point_publications"] == 1
        assert owners[-1].ledger.counters["double_reverse_c0_point_cache_hits"] == 1
        if source in (1, 4, 168, 196, zero_extended_seed, zero_extended_168):
            owner = owners[-1]
            demand = c0_pointed_aperture.C0PointedDemand(source, tick, 414, 4096, 16384)
            exact_source = literal_sources[source, tick - 4]
            views = owner.paired_source_views(demand, len(exact_source))
            assert views is not None
            suffix, reversed_prefix, fifth, carry = views
            exact = exact_source[:416]
            assert bytes(suffix) == exact[::-1]
            assert bytes(reversed_prefix) == exact
            assert fifth == exact[415]
            assert carry == exact[415] // 5
            if source == 1 and tick == 9967:
                assert tuple(exact[411:416]) == (5, 0, 8, 5, 2)
                rail = owner.acquire(demand)
                assert rail is not None and rail.native == expect_native
                assert (rail.prefix_steps, rail.literal_cells, rail.clipped_cells) == (
                    3877,
                    3756814,
                    3580850,
                )
            assert owner.ledger.counters["double_reverse_c0_point_acquisitions"] == 1
            if source == zero_extended_seed:
                rail = owner.acquire(demand)
                assert rail is not None
                assert rail.literal_cells == 3756814 + 1300
                assert (
                    owner.ledger.counters["double_reverse_c0_zero_source_digits"]
                    == 1301
                )
            if source == 168:
                rail = owner.acquire(demand)
                assert rail is not None
                source_168_cells = rail.literal_cells
            if source == zero_extended_168:
                rail = owner.acquire(demand)
                assert rail is not None and source_168_cells is not None
                assert rail.literal_cells == source_168_cells + 1300
                assert (
                    owner.ledger.counters["double_reverse_c0_zero_source_digits"]
                    == 1303
                )
            repeated = owner.paired_source_views(demand, len(exact_source))
            assert repeated is not None
            assert bytes(repeated[1]) == exact
            assert bytes(repeated[0]) == exact[::-1]
            assert owner.ledger.counters["double_reverse_c0_point_acquisitions"] == 1
            advanced = owner.advance_source_pair(demand, len(exact_source))
            assert advanced is not None
            next_width, next_low = advanced
            literal_next = literal_sources[source, tick - 2]
            assert next_width == len(literal_next)
            assert next_low == literal_next[: len(next_low)]
            cells = owner.ledger.counters["double_reverse_c0_rail_pair_cells"]
            assert cells == 2 * len(next_low)
            assert owner.advance_source_pair(demand, len(exact_source)) == advanced
            assert owner.ledger.counters["double_reverse_c0_rail_pair_cells"] == cells
            assert owner.ledger.counters["double_reverse_c0_rail_pair_hits"] == 1
            assert owner.ledger.counters["double_reverse_c0_point_acquisitions"] == 1
    assert len({id(owner) for owner in owners}) == 8
    compiler.clear_powered_cache()
    for extended in (zero_extended_seed, zero_extended_168):
        selected = args.copy()
        selected[selected.index("--seed") + 1] = str(extended)
        with (
            patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS": "0"}),
            redirect_stderr(StringIO()) as errors,
        ):
            assert (
                run(
                    [
                        *selected,
                        "--nth",
                        "9967",
                        "--max-state-bits",
                        "16384",
                        "--spatial-stencil-position",
                        "414",
                    ]
                )
                == 2
            )
        assert "step budget" in errors.getvalue()
        assert "C0 " not in errors.getvalue()

    for tick in (9963, 9969):
        default_args = args.copy()
        default_args[default_args.index("--seed") + 1] = "196"
        with (
            patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS": "0"}),
            redirect_stderr(StringIO()) as errors,
        ):
            assert (
                run(
                    [
                        *default_args,
                        "--nth",
                        str(tick),
                        "--max-state-bits",
                        "16384",
                        "--spatial-stencil-position",
                        "414",
                    ]
                )
                == 2
            )
        assert "step budget" in errors.getvalue()
    for limits in (
        ("--max-state-bits", "15495"),
        ("--max-state-bits", "16384", "--max-steps", "3800"),
    ):
        selected = args.copy()
        selected[selected.index("--seed") + 1] = "196"
        before_native, before_portable = rail_calls, portable_calls
        with ExitStack() as stack:
            trace_rail_execution(stack)
            errors = stack.enter_context(redirect_stderr(StringIO()))
            assert (
                run(
                    [
                        *selected,
                        "--nth",
                        "9963",
                        "--spatial-stencil-position",
                        "414",
                        *limits,
                    ]
                )
                == 2
            )
            assert "step budget" in errors.getvalue()
        assert (rail_calls, portable_calls) == (before_native, before_portable)
    for rejected_seed, state_cap, counter, detail in (
        (
            zero_extended_seed + 1,
            16384,
            "double_reverse_c0_source_guard_refusals",
            "source guard",
        ),
        (
            zero_extended_seed,
            10407,
            "double_reverse_c0_source_bound_refusals",
            "packed-width bound exceeds its budget",
        ),
    ):
        selected = args.copy()
        selected[selected.index("--seed") + 1] = str(rejected_seed)
        before = len(owners)
        with (
            patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS": "1"}),
            patch.object(c0_pointed_aperture.C0PointedOwner, "acquire", trace_owner),
            redirect_stderr(StringIO()) as errors,
        ):
            assert (
                run(
                    [
                        *selected,
                        "--nth",
                        "9967",
                        "--max-state-bits",
                        str(state_cap),
                        "--spatial-stencil-position",
                        "414",
                    ]
                )
                == 2
            )
        assert "step budget" in errors.getvalue()
        assert detail in errors.getvalue()
        assert len(owners) > before and owners[-1].ledger.counters[counter] >= 1

    for position, options, legacy in (
        ("414", ("--max-state-bits", "3903"), False),
        ("414", ("--max-steps", "1788"), False),
        ("417", (), False),
        ("414", ("--max-state-bits", "15495"), True),
        ("414", ("--max-state-bits", "16384", "--max-steps", "3874"), True),
    ):
        with (
            patch.dict(
                os.environ, {"NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS": str(int(legacy))}
            ),
            redirect_stderr(StringIO()) as errors,
        ):
            assert (
                run(
                    [
                        *args,
                        "--nth",
                        "9967",
                        "--spatial-stencil-position",
                        position,
                        *options,
                    ]
                )
                == 2
            )
        assert "step budget" in errors.getvalue()

    # The one-rail responses can disagree at position 415. A checked source
    # aperture may still resolve the public observation at that position.
    assert (
        route(
            seed,
            9967,
            415,
            max_steps=4096,
            max_state_bits=16384,
            ledger=ResourceLedger(),
        )
        is None
    )

    ledger = ResourceLedger(max_nodes=1024)
    with patch.object(c0_pointed_aperture, "_native", forbidden):
        try:
            route(seed, 9967, 414, max_steps=4096, max_state_bits=16384, ledger=ledger)
        except BlockContextBudgetExceeded as error:
            assert "node" in str(error)
        else:
            raise AssertionError("tight scratch admitted a physical aperture")
    assert ledger.nodes == ledger.entries == 0
    summaries = [asdict(point) for point in observed]
    for summary in summaries:
        summary["source_low"] = summary["source_low"].hex()
        summary["source_next_low"] = summary["source_next_low"].hex()
    print(json.dumps(summaries))


def bounded_c0_case(expect_native: bool) -> None:
    """Exercise the same issued C0 point and budget refusal at a short horizon."""
    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    seed, generation, position = 1, 30, 3
    value = seed
    for _ in range(generation):
        value = 2 * int(str(value)[::-1])
    text = str(value)
    expected = int(text[-position - 1])
    observed: list[
        tuple[c0_pointed_aperture.C0PointedAperture | None, ResourceLedger]
    ] = []
    route = c0_pointed_aperture.c0_pointed_aperture

    def trace_route(
        source: int,
        tick: int,
        coordinate: int,
        *,
        max_steps: int,
        max_state_bits: int,
        ledger: ResourceLedger,
        retain_source: bool = False,
    ) -> c0_pointed_aperture.C0PointedAperture | None:
        result = route(
            source,
            tick,
            coordinate,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            ledger=ledger,
            retain_source=retain_source,
        )
        observed.append((result, ledger))
        return result

    def forbid_full_term(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("bounded C0 request opened the full term")

    common = [
        "2rev10",
        "--seed",
        str(seed),
        "--nth",
        str(generation),
        "--max-state-bits",
        "1024",
        "--no-value",
        "--info",
        "spatial.stencil",
        "--spatial-stencil-position",
        str(position),
        "--format",
        "json",
    ]
    toggles = {
        "NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS": "1",
        "NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY": str(int(expect_native)),
    }
    with (
        patch.dict(os.environ, toggles),
        patch.object(c0_pointed_aperture, "c0_pointed_aperture", trace_route),
    ):
        with patch.object(DoubleReverseTerm, "__init__", forbid_full_term):
            with redirect_stdout(StringIO()) as output:
                assert run([*common, "--max-steps", "29"]) == 0
        point, ledger = observed[-1]
        assert point is not None
        if not expect_native:
            assert not point.native
        assert (point.prefix_steps, point.paired_steps) == (16, 7)
        assert ledger.counters["double_reverse_c0_point_acquisitions"] == 1
        assert ledger.counters["double_reverse_c0_point_publications"] == 1
        with redirect_stderr(StringIO()) as errors:
            assert run([*common, "--max-steps", "12"]) == 2
    packet = json.loads(output.getvalue())["info"]["spatial.stencil"]
    assert (packet["digit"], packet["width"]) == (expected, len(text))
    assert packet["scope"] == "source-certified pointed cylinder"
    refused, refused_ledger = observed[-1]
    assert refused is None
    assert refused_ledger.counters.get("double_reverse_c0_point_publications", 0) == 0
    assert refused_ledger.counters["double_reverse_c0_source_budget_refusals"] >= 1
    assert (
        "C0 physical state, packed width, step or work budget exceeded"
        in errors.getvalue()
    )


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[2] == "bounded":
        bounded_c0_case(sys.argv[1] == "native")
    else:
        main(sys.argv[1] == "native")
