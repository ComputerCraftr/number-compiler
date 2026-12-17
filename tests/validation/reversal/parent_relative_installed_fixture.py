"""Check installed reflected cut issuers against literal multiplication."""

from __future__ import annotations

import contextlib
import io
import json
import os
import platform
import sys
from contextlib import ExitStack, contextmanager
from dataclasses import replace
from math import comb
from typing import TYPE_CHECKING
from unittest.mock import patch

from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.resources.metric_keys.native_reverse import NATIVE_DIAGONAL_TILES
from number_compiler.sequences.double_reverse.parent_relative_rails import (
    RelativeRailReadout,
    solve_relative_rails,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.reflected_boundary_return import (
    prepare_parent_cut_1139,
    prepare_shared_band_parent,
)

if TYPE_CHECKING:
    from collections.abc import Generator, Sequence

    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.double_reverse.reflected_boundary_return import (
        BandPhaseProjection,
        HermiteBandAction,
        JoinedCutAction,
        JoinedCutProjection,
        ParentCutGuard,
        SharedBandAction,
        SharedBandParent,
    )

_ANCHOR = 30763
_PERIOD = 3456
_CUT = 1140
_STATE_BITS = 65536
_SHARED_ANCHOR = 34148
_SHARED_STATE_BITS = 81920
_POSITIONS = range(1139, 1150)
_RESET_WITNESS = 30773
_EVEN_EMISSIONS = bytes((2 * digit) % 10 for digit in range(256))
_CARRY_OUTLETS = bytes((2 * digit) // 10 if digit < 10 else 0 for digit in range(256))


def _literal_step(row: bytes) -> bytes:
    # Work in multiplication order, then put the new row back in line order.
    raw_digits = row.translate(_EVEN_EMISSIONS)
    inlets = b"\0" + row[:-1].translate(_CARRY_OUTLETS)
    emitted = (int.from_bytes(raw_digits) + int.from_bytes(inlets)).to_bytes(len(row))
    return (bytes((row[-1] // 5,)) + emitted[::-1]).lstrip(b"\0") or b"\0"


def _literal_stream(end: int) -> Generator[tuple[int, bytes, int], None, None]:
    row = b"\x01"
    for tick in range(end):
        following = _literal_step(row)
        yield tick, row, len(following) - len(row)
        row = following


def _literal_label(row: bytes, growth: int, position: int) -> bytes:
    low_left, low_right = row[growth - position - 1], row[growth - position - 2]
    high_left, high_right = row[position - 1 : position + 1]
    return bytes(
        (
            low_left,
            low_right,
            high_left,
            high_right,
            high_left // 5,
            low_right // 5,
            growth,
        )
    )


def _literal_rows(anchor: int, end: int) -> dict[int, tuple[int, bytes]]:
    return {
        tick: (len(row), _literal_label(row, growth, _CUT - 1))
        for tick, row, growth in _literal_stream(end)
        if tick >= anchor
    }


def _bounded_physical_source(row: bytes, *, preserve_parity: bool = False) -> bytes:
    """Retain the exact distant collars with a bounded, disjoint interior."""
    if len(row) < 2400 or any(digit > 9 for digit in row):
        raise ValueError("literal source does not contain two admitted collars")
    gap = 32 + (len(row) % 2) if preserve_parity else 32
    return row[:1200] + bytes(gap) + row[-1200:]


def _literal_bounded_rows(
    source: bytes,
) -> tuple[list[tuple[int, tuple[bytes, ...]]], list[tuple[int, tuple[bytes, ...]]]]:
    """Continue one bounded physical seed independently for two clock turns."""
    shared: list[tuple[int, tuple[bytes, ...]]] = []
    hermite: list[tuple[int, tuple[bytes, ...]]] = []
    row = source
    for _ in range(2 * _PERIOD):
        following = _literal_step(row)
        growth = len(following) - len(row)
        shared.append(
            (len(row), tuple(_literal_label(row, growth, p) for p in _POSITIONS))
        )
        hermite.append(
            (len(row), tuple(_literal_label(row, growth, p) for p in range(1152, 1170)))
        )
        row = following
    return shared, hermite


def _literal_rows_and_bounded_source(
    anchor: int, end: int
) -> tuple[dict[int, tuple[int, bytes]], bytes]:
    """Retain exact literal assertions and issue only the distant collars."""
    result: dict[int, tuple[int, bytes]] = {}
    source: bytes | None = None
    for tick, row, growth in _literal_stream(end):
        if tick == anchor:
            source = _bounded_physical_source(row)
        if tick >= anchor:
            result[tick] = (len(row), _literal_label(row, growth, _CUT - 1))
    if source is None:
        raise AssertionError("literal source anchor is missing")
    return result, source


def _endpoint_budget(
    term: DoubleReverseTerm,
    mode: str,
    work_key: str = keys.DOUBLE_REVERSE_NATIVE_DENSE_ENDPOINTS,
) -> tuple[int, int]:
    term.prepare_endpoint()
    ledger = term.resource_ledger
    assert bool(ledger.counters.get(work_key, 0)) == (mode == "native")
    return ledger.nodes, ledger.entries


def _label_bytes(label: JoinedCutProjection | BandPhaseProjection) -> bytes:
    return bytes(
        (
            *label.low_pair,
            *label.high_pair,
            label.low_incoming_carry,
            label.high_incoming_carry,
            label.growth,
        )
    )


@contextmanager
def _refusal(message: str) -> Generator[None, None, None]:
    try:
        yield
    except ValueError as error:
        assert message in str(error), error
    else:
        raise AssertionError("invalid relative cut was admitted")


def _compare(action: JoinedCutAction, literal: dict[int, tuple[int, bytes]]) -> None:
    for tick, (width, digits) in literal.items():
        label = action.read(tick)
        assert label.anchor_generation == _ANCHOR
        assert (label.generation, label.width, label.position) == (
            tick,
            width,
            _CUT - 1,
        )
        assert _label_bytes(label) == digits


def _ambiguous_parity(
    parent: Sequence[bytes],
    growth: Sequence[int],
    entries: Sequence[int],
    domains: Sequence[int],
) -> RelativeRailReadout:
    altered = list(domains)
    assert altered[0] & (1 << 8)
    # Nine has the same multiplication threshold as eight. It changes the
    # reflected leading digit because their parity differs.
    altered[0] |= 1 << 9
    return solve_relative_rails(parent, growth, entries, altered)


def _checked_child_cut(
    parent: ParentCutGuard, ledger: ResourceLedger, baseline: tuple[int, int]
) -> JoinedCutAction:
    with _refusal("relative digit support splits at phase 90"):
        parent.prepare_child_cut_1140(context=10)
    with _refusal("budget"):
        parent.prepare_child_cut_1140(max_states=_PERIOD)
    assert (ledger.nodes, ledger.entries) == baseline
    child = parent.prepare_child_cut_1140()
    assert (child.checked_states, child.checked_edges) == (25059, 250590)
    assert child.projection_work == (973, 1728, 1728)
    return child


def _selected_source(mode: str) -> None:
    literal = _literal_rows(_ANCHOR, _ANCHOR + 2 * _PERIOD)
    primitive = tuple(literal[i][1] for i in range(_ANCHOR, _ANCHOR + _PERIOD))
    for divisor in range(1, _PERIOD):
        if _PERIOD % divisor == 0:
            assert any(
                label != primitive[i % divisor] for i, label in enumerate(primitive)
            )

    with DoubleReverseTerm(
        1, _ANCHOR, max_steps=_ANCHOR, max_state_bits=_STATE_BITS
    ) as term:
        with _refusal("issued endpoint"):
            prepare_parent_cut_1139(term)
        before = _endpoint_budget(term, mode)
        ledger = term.resource_ledger
        with patch.object(
            DoubleReverseTerm,
            "prepare_endpoint",
            side_effect=AssertionError("replayed source"),
        ):
            with (
                prepare_parent_cut_1139(term) as parent,
                patch.object(
                    DoubleReverseTerm,
                    "issued_symbols",
                    side_effect=AssertionError("reopened the parent's issued collar"),
                ),
            ):
                after_parent = ledger.nodes, ledger.entries
                with _refusal("not issued"):
                    replace(parent)
                if mode == "native":
                    with (
                        patch(
                            "number_compiler.sequences.double_reverse."
                            "reflected_boundary_return.solve_relative_rails",
                            side_effect=_ambiguous_parity,
                        ),
                        _refusal("parity support splits at phase 0"),
                    ):
                        parent.prepare_child_cut_1140()
                child = _checked_child_cut(parent, ledger, after_parent)
            with _refusal("closed"):
                parent.prepare_child_cut_1140()

        # The child can release the checked parent tables before serving reads.
        with (
            child,
            patch.object(
                DoubleReverseTerm,
                "issued_symbols",
                side_effect=AssertionError("reopened collar"),
            ),
            patch.object(
                DoubleReverseTerm,
                "prepare_endpoint",
                side_effect=AssertionError("replayed source"),
            ),
        ):
            _compare(child, literal)
            with _refusal("target"):
                child.read(_ANCHOR - 1)
            with _refusal("state"):
                child.read(10**12)
            with _refusal("not issued"):
                replace(child)
        assert (ledger.nodes, ledger.entries) == before
        with _refusal("closed"):
            child.read(_ANCHOR)


def _bounded_parent_cut() -> None:
    """Check the same source-owned parent and child cut from bounded collars."""
    row = next(
        row for tick, row, _growth in _literal_stream(_ANCHOR + 1) if tick == _ANCHOR
    )
    source_row = _bounded_physical_source(row, preserve_parity=True)
    seed = int(bytes(digit + ord("0") for digit in source_row))
    with DoubleReverseTerm(seed, 0, max_steps=1, max_state_bits=_STATE_BITS) as term:
        with _refusal("issued endpoint"):
            prepare_parent_cut_1139(term)
        term.prepare_endpoint()
        ledger = term.resource_ledger
        before = ledger.nodes, ledger.entries
        with patch.object(
            DoubleReverseTerm,
            "prepare_endpoint",
            side_effect=AssertionError("replayed bounded source"),
        ):
            with prepare_parent_cut_1139(term) as parent:
                after_parent = ledger.nodes, ledger.entries
                with _refusal("not issued"):
                    replace(parent)
                child = _checked_child_cut(parent, ledger, after_parent)
        with (
            child,
            patch.object(
                DoubleReverseTerm,
                "issued_symbols",
                side_effect=AssertionError("reopened bounded source collar"),
            ),
            patch.object(
                DoubleReverseTerm,
                "prepare_endpoint",
                side_effect=AssertionError("replayed bounded source"),
            ),
        ):
            row = source_row
            for tick in range(40):
                following = _literal_step(row)
                growth = len(following) - len(row)
                expected = _literal_label(row, growth, _CUT - 1)
                result = child.read(tick)
                assert (
                    result.anchor_generation,
                    result.generation,
                    result.width,
                    result.position,
                ) == (0, tick, len(row), _CUT - 1)
                assert _label_bytes(result) == expected
                row = following
            with _refusal("target"):
                child.read(-1)
            with _refusal("state"):
                child.read(10**12)
            with _refusal("not issued"):
                replace(child)
        assert (ledger.nodes, ledger.entries) == before
        with _refusal("closed"):
            child.read(0)


def _earlier_anchor() -> None:
    control = _ANCHOR - 1
    literal, source_row = _literal_rows_and_bounded_source(
        control, control + _PERIOD + 1
    )
    assert literal[control][1] != literal[control + _PERIOD][1]
    with DoubleReverseTerm(
        int(bytes(digit + ord("0") for digit in source_row)),
        0,
        max_steps=1,
        max_state_bits=_STATE_BITS,
    ) as term:
        term.prepare_endpoint()
        ledger = term.resource_ledger
        before = ledger.nodes, ledger.entries
        with prepare_parent_cut_1139(term) as parent, _refusal("split"):
            parent.prepare_child_cut_1140()
        assert (ledger.nodes, ledger.entries) == before


def _check_output_bearing_reset(row: bytes) -> None:
    # The outer input changes the next digit even when both outlets stay low.
    assert row[-1143:-1140] == bytes((1, 3, 7))
    changed = bytearray(row)
    changed[-1143] = 6
    digits = tuple(
        _literal_step(_literal_step(candidate))[-1142]
        for candidate in (row, bytes(changed))
    )
    assert digits == (2, 4)
    assert (digits[0] // 5, digits[1] // 5) == (0, 0)


def _shared_expected() -> tuple[
    list[tuple[int, tuple[bytes, ...]]], list[tuple[int, tuple[bytes, ...]]]
]:
    shared: list[tuple[int, tuple[bytes, ...]]] = []
    hermite: list[tuple[int, tuple[bytes, ...]]] = []
    for tick, row, growth in _literal_stream(_SHARED_ANCHOR + 2 * _PERIOD):
        if tick == _RESET_WITNESS:
            _check_output_bearing_reset(row)
        if tick >= _SHARED_ANCHOR:
            shared.append(
                (len(row), tuple(_literal_label(row, growth, p) for p in _POSITIONS))
            )
            hermite.append(
                (
                    len(row),
                    tuple(_literal_label(row, growth, p) for p in range(1152, 1170)),
                )
            )
    return shared, hermite


def _compare_shared(
    band: SharedBandAction,
    expected: list[tuple[int, tuple[bytes, ...]]],
    *,
    generation_base: int = _SHARED_ANCHOR,
) -> None:
    for offset, (width, labels) in enumerate(expected):
        tick = generation_base + offset
        for position, label in zip(_POSITIONS, labels, strict=True):
            result = band.read(tick, position)
            assert (result.generation, result.width, result.position) == (
                tick,
                width,
                position,
            )
            assert _label_bytes(result) == label
    far = 2**4096
    phase = far % _PERIOD
    phase_result = band.read_phase(far, _POSITIONS[-1])
    assert (phase_result.phase, phase_result.position) == (phase, _POSITIONS[-1])
    assert _label_bytes(phase_result) == expected[phase][1][-1]
    with _refusal("state-bit budget"):
        band.read(_SHARED_ANCHOR + far, _POSITIONS[-1])
    with _refusal("band position"):
        band.read_phase(0, _POSITIONS.stop)


def _prepare_shared_band(
    mode: str,
    term: DoubleReverseTerm,
    parent: SharedBandParent,
) -> SharedBandAction:
    with (
        patch.object(
            DoubleReverseTerm,
            "issued_symbols",
            side_effect=AssertionError("reopened the shared source collar"),
        ),
        patch.object(
            DoubleReverseTerm,
            "prepare_endpoint",
            side_effect=AssertionError("replayed the shared source"),
        ),
    ):
        assert (parent.checked_states, parent.checked_edges) == (32250, 322500)
        if mode == "native":
            labels: object = object.__getattribute__(parent, "_labels")
            assert isinstance(labels, bytes)
            # Flip the first quiet selector, then restore the issued word.
            index = 4 * _PERIOD + 1
            changed = labels[:index] + bytes((labels[index] ^ 1,)) + labels[index + 1 :]
            object.__setattr__(parent, "_labels", changed)
            try:
                with _refusal("binding changed"):
                    parent.prepare_band()
            finally:
                object.__setattr__(parent, "_labels", labels)
        band = parent.prepare_band()
    return band


def _check_shared_band(
    term: DoubleReverseTerm,
    band: SharedBandAction,
    expected: list[tuple[int, tuple[bytes, ...]]],
    *,
    generation_base: int = _SHARED_ANCHOR,
) -> None:
    with (
        patch.object(
            DoubleReverseTerm,
            "issued_symbols",
            side_effect=AssertionError("reopened the readout collar"),
        ),
        patch.object(
            DoubleReverseTerm,
            "prepare_endpoint",
            side_effect=AssertionError("replayed the readout source"),
        ),
    ):
        _compare_shared(band, expected, generation_base=generation_base)
        with patch.object(type(term.temporal_engine), "root_of", return_value=-1):
            with _refusal("retired"):
                band.read_phase(0, _POSITIONS[0])


def _prepare_hermite_band(
    term: DoubleReverseTerm,
    parent: SharedBandParent,
) -> HermiteBandAction:
    ledger = term.resource_ledger
    parent_budget = (ledger.nodes, ledger.entries)
    with (
        patch.object(
            DoubleReverseTerm,
            "issued_symbols",
            side_effect=AssertionError("opened a refused source"),
        ),
        _refusal("edge budget"),
    ):
        parent.prepare_hermite_band(max_edges=1)
    assert (ledger.nodes, ledger.entries) == parent_budget
    action = parent.prepare_hermite_band()
    assert (action.checked_states, action.checked_edges) == (27924, 279240)
    assert action.projection_work[0] == 1440
    assert action.packed_transition_evaluations == 55848
    return action


def _check_hermite_band(
    term: DoubleReverseTerm,
    action: HermiteBandAction,
    expected: list[tuple[int, tuple[bytes, ...]]],
    *,
    generation_base: int = _SHARED_ANCHOR,
) -> None:
    positions = range(1152, 1170)
    with (
        patch.object(
            DoubleReverseTerm,
            "issued_symbols",
            side_effect=AssertionError("reopened the source"),
        ),
        patch.object(
            DoubleReverseTerm,
            "prepare_endpoint",
            side_effect=AssertionError("replayed the source"),
        ),
    ):
        for offset, (width, labels) in enumerate(expected):
            for position, label in zip(positions, labels, strict=True):
                result = action.read(generation_base + offset, position)
                assert (result.width, result.position) == (width, position)
                assert _label_bytes(result) == label
        for offset in (0, 1, 73, _PERIOD - 1, _PERIOD):
            row_labels = expected[offset][1]
            for side in ("low", "reflected"):
                for first, last in ((0, 18), (2, 9), (8, 9)):
                    selected = row_labels[first:last]
                    digits = [x[x[6]] if side == "low" else x[3] for x in selected]
                    expected_jet = tuple(
                        sum(
                            value * comb(i, order) * (-1) ** (i - order)
                            for i, value in enumerate(digits)
                            if i >= order
                        )
                        % 16
                        for order in range(3)
                    )
                    jet = action.read_hermite(
                        generation_base + offset,
                        positions.start + first,
                        positions.start + last,
                        side=side,
                    )
                    assert (jet.degree, jet.modulus, jet.length, jet.jet) == (
                        3,
                        16,
                        last - first,
                        expected_jet,
                    )
        far = 2**4096
        assert (
            _label_bytes(action.read_phase(far, positions[-1]))
            == expected[far % _PERIOD][1][-1]
        )
        with _refusal("state-bit budget"):
            action.read(generation_base + far, positions[-1])
        for outside in (1170, 1172):
            with _refusal("Hermite band position"):
                action.read_phase(0, outside)
        with patch.object(type(term.temporal_engine), "root_of", return_value=-1):
            with _refusal("retired"):
                action.read_phase(0, positions.start)
        sealed_labels: object = object.__getattribute__(action, "_labels")
        assert isinstance(sealed_labels, bytes)
        altered = bytes([sealed_labels[0] ^ 1]) + sealed_labels[1:]
        object.__setattr__(action, "_labels", altered)
        try:
            with _refusal("binding changed"):
                action.read_phase(0, positions.start)
        finally:
            object.__setattr__(action, "_labels", sealed_labels)
        with _refusal("not issued"):
            replace(action)


def _verify_native_diagonal() -> None:
    from number_compiler.arithmetic.carry.native_reverse_actions import (
        diagonal_endpoint,
    )
    from number_compiler.resources.ledger import ResourceLedger

    expected = 139
    for _ in range(512):
        expected = 2 * int(str(expected)[::-1])
    ledger = ResourceLedger()
    owner = ledger.register("installed-diagonal-control", "scratch")
    try:
        with patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_REV10_DENSE": "0"}):
            result = diagonal_endpoint(
                ledger,
                owner,
                139,
                2,
                512,
                4096,
                lambda digits, _work: int(digits),
            )
        assert result == expected
        assert ledger.counters[NATIVE_DIAGONAL_TILES] > 0
        assert ledger.nodes == ledger.entries == 0
    finally:
        ledger.mark_disposed(owner)


def _selected_bands(mode: str) -> None:
    if mode == "native":
        _verify_native_diagonal()
    if mode == "pure":
        row = next(
            row
            for tick, row, _growth in _literal_stream(_SHARED_ANCHOR + 1)
            if tick == _SHARED_ANCHOR
        )
        source_row = _bounded_physical_source(row)
        shared, hermite = _literal_bounded_rows(source_row)
        seed = int(bytes(digit + ord("0") for digit in source_row))
        generation_base = 0
    else:
        shared, hermite = _shared_expected()
        seed = 1
        generation_base = _SHARED_ANCHOR
    with DoubleReverseTerm(
        seed,
        generation_base,
        max_steps=max(1, generation_base),
        max_state_bits=_SHARED_STATE_BITS,
    ) as term:
        with _refusal("issued endpoint"):
            prepare_shared_band_parent(term)
        work_key = (
            NATIVE_DIAGONAL_TILES
            if platform.machine().lower() in {"arm64", "aarch64"}
            else keys.DOUBLE_REVERSE_NATIVE_DENSE_ENDPOINTS
        )
        before = _endpoint_budget(term, mode, work_key)
        ledger = term.resource_ledger
        with _refusal("edge budget"):
            prepare_shared_band_parent(term, max_edges=1)
        assert (ledger.nodes, ledger.entries) == before
        with ExitStack() as actions:
            with prepare_shared_band_parent(term) as parent:
                band = actions.enter_context(_prepare_shared_band(mode, term, parent))
                hermite_action = actions.enter_context(
                    _prepare_hermite_band(term, parent)
                )
            _check_shared_band(term, band, shared, generation_base=generation_base)
            _check_hermite_band(
                term, hermite_action, hermite, generation_base=generation_base
            )
        assert (ledger.nodes, ledger.entries) == before


def _joined_hermite_cli() -> None:
    from number_compiler.api.cli import main

    start, count = 1168, 2
    row = next(
        row
        for tick, row, _growth in _literal_stream(_SHARED_ANCHOR + 1)
        if tick == _SHARED_ANCHOR
    )
    # Keep both physical collars and a disjoint interior within the CLI
    # token budget. The deep band test owns the original seed's advance.
    collar_digits, interior_digits = 1200, 32
    source_row = row[:collar_digits] + bytes(interior_digits) + row[-collar_digits:]
    source_growth = len(_literal_step(source_row)) - len(source_row)
    digits = [
        _literal_label(source_row, source_growth, position)[source_growth]
        for position in range(start, start + count)
    ]
    expected = [(digits[0] - digits[1]) % 16, digits[1] % 16]
    assert expected == [3, 1]
    seed = bytes(digit + ord("0") for digit in source_row).decode("ascii")
    args = [
        "2rev10",
        "--seed",
        seed,
        "--nth",
        "0",
        "--max-steps",
        "1",
        "--max-state-bits",
        str(_SHARED_STATE_BITS),
        "--no-value",
        "--info",
        "spatial.hermite",
        "--spatial-band-start",
        str(start),
        "--spatial-band-count",
        str(count),
        "--format",
        "json",
    ]
    from number_compiler.sequences.double_reverse import hermite_band_graph
    from number_compiler.sequences.double_reverse.dyadic_residue import (
        two_tick_aperture,
    )

    original = hermite_band_graph.compile_hermite_graph
    calls = 0

    def checked(
        parent: bytes,
        growth: tuple[int, ...],
        initial: tuple[bytes, bytes],
        **limits: int,
    ) -> hermite_band_graph.HermiteGraph:
        nonlocal calls
        calls += 1
        units = ((1 << (8 * (hermite_band_graph.CONTEXT + 3))) - 1) // 255
        for phase, word in enumerate(initial):
            source = parent[4 * phase + 2 : 4 * phase + 4] + word
            quiet = 1 - growth[phase]
            for exterior in range(10):
                physical = source + bytes((exterior,))
                representative = source + bytes((0 if exterior < 5 else 5,))
                expected_row = two_tick_aperture(
                    physical, quiet, hermite_band_graph.CONTEXT + 2
                )
                assert expected_row == two_tick_aperture(
                    representative, quiet, hermite_band_graph.CONTEXT + 2
                )
                assert expected_row == hermite_band_graph.packed_two_tick_aperture(
                    int.from_bytes(physical, "little"),
                    units,
                    hermite_band_graph.CONTEXT + 2,
                    quiet,
                )
        return original(parent, growth, initial, **limits)

    capture = io.StringIO()
    with (
        contextlib.redirect_stdout(capture),
        patch.object(hermite_band_graph, "compile_hermite_graph", side_effect=checked),
    ):
        assert main(args, shared_cache=False) == 0
    assert calls == 1
    packet = json.loads(capture.getvalue())
    view = packet["info"]["spatial.hermite"]
    assert view["coefficients"] == expected
    assert view["work"] == {
        "states": 27924,
        "inlet_checks": 279240,
        "packed_transitions": 55848,
    }


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "native":
        os.environ["NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY"] = "1"
        os.environ["NUMBER_COMPILER_ENABLE_REV10_DENSE"] = "1"
    case = sys.argv[2] if len(sys.argv) > 2 else "single-cut"
    if case == "earlier-anchor":
        _earlier_anchor()
    elif case == "bounded-parent":
        _bounded_parent_cut()
    elif case == "bands":
        _selected_bands(mode)
    elif case == "hermite-cli":
        _joined_hermite_cli()
    else:
        _selected_source(mode)
