"""Production recursive Q19 border actions, including live-root reclamation."""

from __future__ import annotations

from collections.abc import Callable
from itertools import product
from typing import cast

import pytest

from number_compiler.arithmetic.carry.native_reverse_actions import PairWork
from number_compiler.sequences.reverse_add.carry_boundary import (
    temporal_boolean_ring_2_11,
)
from number_compiler.sequences.reverse_add.execution import q19_broadword_publisher
from tests.support.private_attributes import private_test_attribute


def _literal(half: bytes, center: int, steps: int) -> tuple[bytes, int]:
    for _ in range(steps):
        full = half + (bytes((2 * center,)) if center >= 0 else b"") + half[::-1]
        digits = bytearray()
        carry = 0
        for s in full:
            carry, d = divmod(s + carry, 10)
            digits.append(d)
        if carry:
            digits.append(carry)
        width = len(digits) // 2
        half = bytes(digits[i] + digits[-i - 1] for i in range(width))
        center = digits[width] if len(digits) & 1 else -1
    return half, center


def test_adder_contracts_both_dense_and_spaced_carry_planes() -> None:
    carry_prefix = cast(
        Callable[[int, int, int, int], int],
        private_test_attribute(temporal_boolean_ring_2_11, "_carry_prefix"),
    )
    prefix_carries = cast(
        Callable[..., int],
        private_test_attribute(q19_broadword_publisher, "_prefix_carries"),
    )
    for width in range(1, 9):
        for word in product(range(3), repeat=width):
            for reverse in (False, True):
                for inlet in (0, 1):
                    ordered = word[::-1] if reverse else word
                    c = inlet
                    expected = 0
                    for i, s in enumerate(ordered):
                        c = int(s == 2 or (s == 1 and c))
                        expected |= c << (width - 1 - i if reverse else i)
                    g = sum(int(s == 2) << i for i, s in enumerate(ordered))
                    p = sum(int(s == 1) << i for i, s in enumerate(ordered))
                    direct = carry_prefix(g, p, width, inlet)
                    if reverse:
                        direct = sum(
                            ((direct >> i) & 1) << (width - 1 - i) for i in range(width)
                        )
                    assert direct == expected
                    forced = sum(int(s == 2) << (6 * i) for i, s in enumerate(word))
                    propagate = sum(int(s == 1) << (6 * i) for i, s in enumerate(word))
                    if inlet:
                        forced |= propagate & (1 << (6 * (width - 1 if reverse else 0)))
                    got = prefix_carries(
                        forced, propagate, width, reversed_order=reverse
                    )
                    assert got == sum(
                        ((expected >> i) & 1) << (6 * i) for i in range(width)
                    )


@pytest.mark.parametrize("motif,center", [(b"\x12", -1), (b"\x01\x0c", 7)])
def test_opt_in_recursive_frontier_and_resource_reclamation(
    monkeypatch: pytest.MonkeyPatch, motif: bytes, center: int
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    half = motif * (4096 // len(motif))
    steps = 128
    expected = _literal(half, center, steps)
    monkeypatch.setenv("NUMBER_COMPILER_Q19_BORDER_MACRO", "1")
    target, middle, receipt = native.add_folded(half, center, steps, 1 << 17)
    work = PairWork(*receipt)
    assert (target, middle) == expected
    assert work.frontier_steps == steps
    assert work.frontier_hits > 0 and work.frontier_skipped_columns > 0
    assert work.frontier_reclaims > 0
    assert work.tile_cores == 0 and work.joins == 0 and work.pulls == 0
    assert work.table_bytes <= 1 << 17
    monkeypatch.delenv("NUMBER_COMPILER_Q19_BORDER_MACRO")
    monkeypatch.delenv("NUMBER_COMPILER_Q19_BIRTH_MARKER", raising=False)
    target, middle, disabled = native.add_folded(half, center, steps, 4 << 20)
    assert (target, middle) == expected
    assert PairWork(*disabled).frontier_probes == 0
    assert PairWork(*disabled).tile_macro_spans == 0


def test_recursive_marked_source_actions_on_irregular_repeated_fields(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    # The audit mode admits exact repeated input grammars without the
    # conservative uniformizing dispatch-cost gate. Correctness is the same.
    monkeypatch.setenv("NUMBER_COMPILER_Q19_BORDER_MACRO", "all-repeats")
    half = bytes(range(1, 19)) * 64
    for center in (-1, 0, 5, 9):
        target, middle, receipt = native.add_folded(half, center, 97, 4 << 20)
        assert (target, middle) == _literal(half, center, 97)
        assert PairWork(*receipt).frontier_steps > 0


@pytest.mark.parametrize("center", (-1, 7))
def test_uniform_subband_action_composes_with_four_tick_tiles(
    monkeypatch: pytest.MonkeyPatch, center: int
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    # Whole-source uniformization must fail: actual isolated defects and
    # the two physical borders remain ordinary packed tiles.
    source = bytearray((18,)) * 4096
    source[0], source[1024], source[3072] = 14, 7, 2
    half = bytes(source)
    steps = 128
    monkeypatch.setenv("NUMBER_COMPILER_Q19_BORDER_MACRO", "0")
    old_half, old_center, disabled = native.add_folded(half, center, steps, 4 << 20)
    monkeypatch.setenv("NUMBER_COMPILER_Q19_BORDER_MACRO", "1")
    actual_half, actual_center, enabled = native.add_folded(
        half, center, steps, 4 << 20
    )
    assert (
        (actual_half, actual_center)
        == (old_half, old_center)
        == _literal(half, center, steps)
    )
    old, work = PairWork(*disabled), PairWork(*enabled)
    assert work.frontier_steps == 0
    assert work.tile_macro_spans > 0 and work.tile_macro_source_words > 0
    assert 0 < work.tile_cores < old.tile_cores
    assert work.tile_cores + work.tile_macro_cores == old.tile_cores
    assert work.tile_actions == old.tile_actions == steps // 4


@pytest.mark.parametrize("center", (-1, 7))
def test_birth_marker_span_replaces_mixed_reset_tiles(
    monkeypatch: pytest.MonkeyPatch, center: int
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    source = bytes((15, 6)) * 8192
    monkeypatch.setenv("NUMBER_COMPILER_Q19_BORDER_MACRO", "1")
    monkeypatch.setenv("NUMBER_COMPILER_Q19_BIRTH_MARKER", "0")
    a, b, off = native.add_folded(source, center, 4, 4 << 20)
    monkeypatch.setenv("NUMBER_COMPILER_Q19_BIRTH_MARKER", "1")
    c, d, on = native.add_folded(source, center, 4, 4 << 20)
    assert (a, b) == (c, d) == _literal(source, center, 4)
    old, new = PairWork(*off), PairWork(*on)
    assert new.tile_marker_spans > 0 and new.tile_marker_cores > 0
    assert old.tile_marker_cores == 0
    assert old.tile_cores == new.tile_cores + new.tile_marker_cores


@pytest.mark.parametrize("center", (-1, 7))
def test_restored_frontier_keeps_main_exact_width_receipt(center: int) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    source = bytes((18,)) * 4096
    pairs, middle = source, center
    visits = 0
    for _ in range(128):
        visits += 2 * len(pairs) + (middle >= 0)
        pairs, middle = _literal(pairs, middle, 1)
    for method in (native.add_folded_width, native.add_folded_joint4_width):
        assert method(source, center, 128, 300000) == (pairs, middle, visits)
