"""Finite safety and contextual projective-lift regression controls."""

from collections import Counter
from fractions import Fraction
from typing import Never

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_finite_safety as safety
from number_compiler.sequences.antihydra.mahler_digit_graph import (
    DIGIT_SAFETY_GRAPH,
    FINE_PORT_CLASSES,
    fine_port_class,
    select_digit_edge,
)
from number_compiler.sequences.antihydra.mahler_harmonic_ring import (
    MahlerFixedOddHarmonicRing,
)
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlock,
    Pow5OrderedBlockSource,
)


def literal_context(
    context: tuple[int, ...], words: tuple[str, ...]
) -> tuple[int, ...]:
    matrix = (1, 0, 0, 1)
    for word in words:
        for left in (context, *((int(digit) + 1, 1, 1, 0) for digit in word)):
            a, b, c, d = matrix
            e, f, g, h = left
            matrix = (
                (a * e + b * g) % 25,
                (a * f + b * h) % 25,
                (c * e + d * g) % 25,
                (c * f + d * h) % 25,
            )
    return matrix


def forbidden(*_args: object, **_kwargs: object) -> Never:
    raise AssertionError("admitted quotient opened a source row or harmonic ring")


def test_graph_partition_and_early_refusal(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_MAHLER_DIGIT_REFUSAL", "1")
    assert sum(map(len, DIGIT_SAFETY_GRAPH)) == 100
    assert sum(map(bool, DIGIT_SAFETY_GRAPH)) == 30
    counts = Counter(FINE_PORT_CLASSES)
    assert len(counts) == 382 and counts[0] == 750 and counts[1] == 370
    assert all(count == 1 for key, count in counts.items() if key >= 2)
    for source in range(1, 81):
        for cell in range(150):
            tail = Fraction(cell, 300)
            following = (3 * tail - (source & 1)) / 2
            edge = select_digit_edge(source, tail)
            assert (edge is not None) == (0 <= following < Fraction(1, 2))
            label = fine_port_class(source, tail)
            assert (label == 0) == (edge is None)
            if edge is not None:
                endpoint = (3 * source + (source & 1)) // 2
                assert edge.destination == 10 * (endpoint % 10) + int(10 * following)
                if label == 1:
                    second = (3 * following - (endpoint & 1)) / 2
                    assert not 0 <= second < Fraction(1, 2)
    monkeypatch.setattr(MahlerFixedOddHarmonicRing, "from_source", forbidden)
    first = safety.certify_finite_safety(
        1, Fraction(1, 10), 2, reserve_bits=lambda _: None
    )
    assert first["first_unsafe_tick"] == 1
    # Use a genuine class-1 source, not an assumed parity word.
    for source in range(1, 21):
        for cell in range(75):
            tail = Fraction(2 * cell + 1, 300)
            if fine_port_class(source, tail) == 1:
                result = safety.certify_finite_safety(
                    source, tail, 2, reserve_bits=lambda _: None
                )
                assert result["first_unsafe_tick"] == 2
                assert result["integer_endpoint"] == (3 * source + (source & 1)) // 2


def test_projective_context_all_lifts_without_children(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    words = ("5", "25", "125")
    with Pow5OrderedBlockSource(ledger) as source:
        block = source.next_block(8, 100)
        with block.context_action(((0, 1), (1, 2), (3, 3)), (2, 1, 1, 0)) as action:
            monkeypatch.setattr(Pow5OrderedBlock, "segment", forbidden)
            for scalar in (1, 7, 18, 24):
                for x in range(5):
                    for y in range(5):
                        for z in range(5):
                            context = tuple(
                                scalar * entry % 25
                                for entry in (
                                    2 + 10 * x + 5 * y,
                                    1 + 5 * x,
                                    1 + 10 * z - 5 * x,
                                    5 * z,
                                )
                            )
                            assert action.project(context) == literal_context(
                                context, words
                            )
    assert ledger.nodes == ledger.entries == 0
