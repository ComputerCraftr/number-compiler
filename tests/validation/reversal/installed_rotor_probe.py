"""Trace installed rotor dispatch without changing the installed extension."""

import argparse
import hashlib
import json
import os
import sys
from collections.abc import Callable
from pathlib import Path
from types import FrameType
from typing import Any

import number_compiler
from number_compiler import (
    DoubleReverseTermQuery,
    FiveReverseTermQuery,
    NumberCompiler,
    kernels,
)
from number_compiler.api.reverse_payloads import (
    DoubleReverseTermPayload,
    FiveReverseTermPayload,
)
from number_compiler.arithmetic.carry.reflected_h_power import padded_h_cell


def sweep(row: bytes, steps: int, multiplier: int) -> bytes:
    values = tuple(row)
    for _ in range(steps):
        values = tuple(
            padded_h_cell(values[i - 1] if i else 0, value, multiplier)
            for i, value in enumerate(values)
        )
    return bytes(values)


def check_case(
    kernel: Callable[..., Any],
    left: bytes,
    right: bytes,
    motif: bytes,
    multiplier: int,
    span: int,
    phase: int,
) -> tuple[int, int, int]:
    legacy = kernel(left, right, motif, multiplier, span)
    packet = kernel(left, right, motif, multiplier, span, phase)
    if legacy is None or packet is None:
        raise AssertionError("expected an admitted periodic rotor")
    if packet[:3] != legacy[:3]:
        raise AssertionError("cone changed the legacy output")
    if packet[0] != sweep(left, span, multiplier):
        raise AssertionError("left fringe differs from literal sweeps")
    if packet[1] != sweep(right + bytes(span), span, multiplier)[span:]:
        raise AssertionError("right fringe differs from literal sweeps")
    return packet[7], packet[9], packet[10]


def check_cones(multiplier: int, kernel: Callable[..., Any]) -> None:
    span = 128
    motif = bytes((14, 85) if multiplier == 2 else (15, 84))
    rows: list[dict[str, int | str]] = []
    for extra in (0, 2):
        left = bytes((23, 41)[:extra]) + motif * (span // len(motif))
        right = motif * (span // len(motif)) + bytes((62, 37)[:extra])
        variants: tuple[str, ...] = ("valid", "left-halo", "right-halo", "bad-phase")
        if extra:
            variants += ("left-fringe", "right-fringe")
        for variant in variants:
            lhs, rhs = bytearray(left), bytearray(right)
            phase = 0
            if variant == "left-halo":
                lhs[-1] = (lhs[-1] + 1) % 100
            elif variant == "right-halo":
                rhs[0] = (rhs[0] + 1) % 100
            elif variant == "bad-phase":
                phase = len(motif)
            elif variant == "left-fringe":
                lhs[0] = (lhs[0] + 1) % 100
            elif variant == "right-fringe":
                rhs[-1] = (rhs[-1] + 1) % 100
            visits, cone, comparisons = check_case(
                kernel, bytes(lhs), bytes(rhs), motif, multiplier, span, phase
            )
            rows.append(
                {
                    "extra": extra,
                    "variant": variant,
                    "visits": visits,
                    "cone": cone,
                    "comparisons": comparisons,
                }
            )
    # Same rotor and zero exterior, distinct physical predecessors. Each
    # response must follow its actual ordered source, even when early
    # predecessor cells later both become zero.
    left_first = bytes((0, 0)) + motif * (span // len(motif))
    left_second = bytes((0, 5 if multiplier == 2 else 2)) + motif * (span // len(motif))
    right = motif * (span // len(motif)) + bytes((62, 37))
    zero_rows: list[dict[str, int]] = []
    for left in (left_first, left_second):
        visits, cone, comparisons = check_case(
            kernel, left, right, motif, multiplier, span, 0
        )
        zero_rows.append({"visits": visits, "cone": cone, "comparisons": comparisons})
    first_packet = kernel(left_first, right, motif, multiplier, span, 0)
    second_packet = kernel(left_second, right, motif, multiplier, span, 0)
    if (
        first_packet is None
        or second_packet is None
        or first_packet[0] == second_packet[0]
    ):
        raise AssertionError(
            "different physical predecessors lost their ordered response"
        )

    cells = [1, 66] if multiplier == 2 else [2, 6]
    while len(cells) < 15:
        cells.append(padded_h_cell(cells[-2], cells[-1], multiplier))
    motif = bytes(cells)
    phase = (-8) % len(motif)
    left = bytes((23, 41)) + motif[:8]
    right = bytes(motif[(phase + i) % len(motif)] for i in range(8)) + bytes((62, 37))
    phase_rows: list[dict[str, int]] = []
    for supplied in (phase, (phase + 1) % len(motif)):
        visits, cone, comparisons = check_case(
            kernel, left, right, motif, multiplier, 8, supplied
        )
        phase_rows.append({"visits": visits, "cone": cone, "comparisons": comparisons})
    print(
        json.dumps(
            {
                "native": True,
                "rows": rows,
                "phase_rows": phase_rows,
                "zero_rows": zero_rows,
            }
        )
    )


def distinct_fringe_probe(multiplier: int, module: object) -> None:
    """Check a finite SLP source, both physical fringes, and cap refusal."""
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.arithmetic.automata.temporal_cone import (
        CarrySpacetimePower,
        TemporalSquareScratchCapacityRefused,
        TemporalSquareScratchReservation,
    )
    from number_compiler.arithmetic.carry.reflected_h_periodic import (
        periodic_cell_parts,
        periodic_kernels,
        periodic_rotor_kernel,
    )
    from number_compiler.arithmetic.carry.reflected_h_slp_summary import (
        exact_periodic_cell_source,
    )
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.resources.owned_memo import LedgerReservation

    motif = (14, 85) if multiplier == 2 else (15, 84)
    source: tuple[int, ...] = (23, 41) + motif * 300 + (62, 37)
    parts = periodic_cell_parts(source)
    if parts is None or parts != (2, 2, 2):
        raise ValueError("source fringe or repeated middle changed")
    calls: list[str] = []

    def profile(_frame: FrameType, event: str, arg: object) -> None:
        if event == "c_call" and getattr(arg, "__self__", None) is module:
            name = getattr(arg, "__name__", None)
            if type(name) is str:
                calls.append(name)

    def execute(cap: int | None) -> tuple[tuple[int, ...] | None, dict[str, int]]:
        ledger = ResourceLedger(max_nodes=cap, max_cache_entries=cap)
        owner = ledger.register("distinct-rotor", "scratch")
        arena = LedgerSLPArena(ledger, "distinct-rotor", "grammar")
        try:
            root = exact_periodic_cell_source(arena, source, parts)
            if arena.materialize(root) != source:
                raise AssertionError("SLP did not preserve the checked source")
            actions = periodic_kernels(multiplier)
            rotor = periodic_rotor_kernel(multiplier)
            if actions is None or rotor is None:
                raise ValueError("installed native rotor missing")
            with TemporalSquareScratchReservation(
                LedgerReservation(ledger, owner)
            ) as scratch:
                bank = CarrySpacetimePower(
                    scratch,
                    None,
                    None,
                    cell_action=lambda left, right: padded_h_cell(
                        left, right, multiplier
                    ),
                    ring_batch=actions[0],
                    ring_edges=actions[1],
                    ring_rotor=rotor,
                )
                try:
                    result = bank.advance_blocks_slp(arena, root, 128)
                    output = arena.materialize(result)
                    stats = bank.stats
                    return output, {
                        "splices": stats.cyclic_rotor_splices,
                        "compositions": stats.cyclic_rotor_compositions,
                        "source_cells": stats.cyclic_rotor_source_cells,
                        "edge_visits": stats.cyclic_rotor_edge_cells,
                        "witness_comparisons": stats.cyclic_rotor_witness_comparisons,
                        "source_walk_tasks": ledger.counters.get(
                            "reflected_h_source_walk_tasks", 0
                        ),
                        "source_walk_nodes": ledger.counters.get(
                            "reflected_h_source_walk_nodes", 0
                        ),
                        "source_walk_digits": ledger.counters.get(
                            "reflected_h_source_walk_digits", 0
                        ),
                        "source_walk_fallbacks": ledger.counters.get(
                            "reflected_h_source_walk_fallbacks", 0
                        ),
                        "source_point_digits": ledger.counters.get(
                            "reflected_h_source_point_digits", 0
                        ),
                    }
                finally:
                    bank.release_temporary_storage()
        except TemporalSquareScratchCapacityRefused:
            if cap is None:
                raise
            return None, {}
        finally:
            arena.dispose()
            ledger.mark_disposed(owner)

    try:
        sys.setprofile(profile)
        actual, stats = execute(None)
        if calls != ["periodic_rotor_splice"]:
            raise AssertionError("expected one real native rotor entry")
        calls.clear()
        refused, _ = execute(80)
        if refused is not None or calls:
            raise AssertionError("scratch cap did not refuse before native work")
    finally:
        sys.setprofile(None)
    expected: tuple[int, ...] = source + (0,) * 128
    for _ in range(128):
        expected = tuple(
            padded_h_cell(expected[index - 1] if index else 0, value, multiplier)
            for index, value in enumerate(expected)
        )
    if actual != expected:
        raise AssertionError("native SLP differs from literal finite sweeps")
    print(
        json.dumps(
            {
                "source_parts": list(parts),
                "source_length": len(source),
                "output_length": len(expected),
                "full_literal_match": True,
                "native_calls": 1,
                "cap_refused_before_native": True,
                "stats": stats,
            },
            sort_keys=True,
        )
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--multiplier", type=int, choices=(2, 5), required=True)
    parser.add_argument("--mode", choices=("native", "pure"), required=True)
    parser.add_argument(
        "--case",
        choices=(
            "rotor",
            "short",
            "miss",
            "slp-fringes",
            "cones",
            "source-zero-fringe",
        ),
        required=True,
    )
    parser.add_argument("--cache", choices=("fresh", "polluted"), required=True)
    parser.add_argument("--seed", type=int)
    args = parser.parse_args()
    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise ValueError("probe did not import the installed package")
    for name in ("NUMBER_COMPILER_ENABLE_5REV10_NATIVE",):
        os.environ.pop(name, None)
    os.environ.update(
        NUMBER_COMPILER_ENABLE_NATIVE_REVERSE="1",
        NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE="1",
        NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5="1",
        NUMBER_COMPILER_EXPERIMENTAL_PERIODIC_ROTOR="1",
    )
    module = kernels.reflected_multiply_module()
    calls: list[str] = []

    def profile(_frame: FrameType, event: str, arg: object) -> None:
        if (
            event == "c_call"
            and module is not None
            and getattr(arg, "__self__", None) is module
        ):
            name: object = getattr(arg, "__name__", None)
            if type(name) is str:
                calls.append(name)

    if args.mode == "native" and (
        module is None or not callable(getattr(module, "periodic_rotor_splice", None))
    ):
        raise ValueError("native rotor binding missing")
    if args.mode == "pure" and module is not None:
        raise ValueError("pure wheel unexpectedly has native binding")
    if args.case == "cones":
        if module is None:
            print(json.dumps({"native": False}))
        else:
            check_cones(args.multiplier, module.periodic_rotor_splice)
        return
    if args.case == "slp-fringes":
        if args.mode != "native" or module is None:
            raise ValueError("distinct fringe test requires the native rotor")
        distinct_fringe_probe(args.multiplier, module)
        return
    motif = (
        ("4158" if args.multiplier == 2 else "5148") if args.case != "miss" else "1234"
    )
    if args.case == "source-zero-fringe":
        if args.multiplier != 5 or args.seed is None or args.seed <= 0:
            raise ValueError("issued zero fringe requires the provided five source")
        seed, ticks = args.seed, 258
    else:
        if args.seed is not None:
            raise ValueError("seed is only valid for the issued zero fringe")
        seed = int(motif * 300)
        ticks = 15 if args.case == "short" else 257
    expected = seed
    for _ in range(ticks):
        expected = args.multiplier * int(str(expected)[::-1])
    query = DoubleReverseTermQuery if args.multiplier == 2 else FiveReverseTermQuery
    compiler = NumberCompiler(shared_cache=False)
    if args.cache == "polluted":
        for index in range(8):
            compiler.project(query(32, seed=100 + index)).materialize(max_bits=4096)
    result = compiler.project(query(ticks, seed=seed, max_state_bits=50000))
    payload = result.payload
    if not isinstance(payload, (DoubleReverseTermPayload, FiveReverseTermPayload)):
        raise ValueError("unexpected installed rotor payload")
    try:
        sys.setprofile(profile)
        actual = result.materialize(max_bits=50000)
        if actual != expected:
            raise AssertionError("installed rotor output differs from literal")
        counters = dict(payload.term.resource_ledger.counters)
        calls_before_warm = list(calls)
        if result.materialize(max_bits=50000) != actual:
            raise AssertionError("warm owner changed the result")
        if calls != calls_before_warm:
            raise AssertionError("warm owner repeated a native call")
        print(
            json.dumps(
                {
                    "calls": calls,
                    "counters": counters,
                    "sha256": hashlib.sha256(str(actual).encode()).hexdigest(),
                },
                sort_keys=True,
            )
        )
    finally:
        sys.setprofile(None)
        payload.term.dispose()
        compiler.clear_powered_cache()


if __name__ == "__main__":
    main()
