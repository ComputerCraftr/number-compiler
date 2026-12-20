"""Self-contained cut-109 free-right selector regression (not seed-entry authority).

Reconstructs the unrestricted 72-block complementary-rail aperture graph at
seed-1 cut 109 (zero-based depth 108, with the fixed left port at depth 107)
directly from literal seed-1 evolution at tick 2,224 with a free right inlet
u in {0, 1}. No external archive is used.

This regression verifies:
1. Single-pass carry steps compose to the shared ``relative_cell_with_carry``.
2. At width 13 (narrower than the closing width), a one-sheet closed path
   exists under the 72-block periodic left port.
3. At width 14 (the closing width), the recurrent graph has 852 states across
   the 72 blocks, zero one-sheet closed paths (every return switches sheet),
   and the earliest toggling threshold bit uniquely determines all four-phase
   cut-109 digits on both recurrent graph sheets. The two words match the
   finite literal seed-1 sheets, without asserting how the selector labels them.
"""

from __future__ import annotations

import pytest

from number_compiler.sequences.double_reverse.packed_c0_aperture import (
    reverse_double_digits,
)
from number_compiler.sequences.double_reverse.parent_relative_rails import (
    relative_cell_with_carry,
)
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    edge_phase_of_integer,
)

pytestmark = pytest.mark.validation

_ANCHOR = 2224
_PORT_PERIOD = 72
_PORT_COLUMN = 107


def _carry_step(digit: int, inlet: int) -> int:
    return (2 * digit + int(inlet >= 5)) % 10


def _complementary_digit(row: tuple[int, ...], tick: int, depth: int) -> int:
    return row[depth] if tick % 2 else row[-1 - depth]


def _step_aperture(
    state: int, width: int, port: tuple[int, int, int, int]
) -> (
    tuple[int, int, tuple[tuple[int, int, int, int], tuple[int, int, int, int]]] | None
):
    digits = [(state // (10**idx)) % 10 for idx in range(width)]
    h0 = _carry_step(digits[0], 5 if port[0] else 0)
    if int(h0 >= 5) != port[1]:
        return None
    h_row = [h0, *(_carry_step(digits[i], digits[i - 1]) for i in range(1, width))]
    targets: list[int] = []
    reads: list[tuple[int, int, int, int]] = []
    for right_inlet in (0, 1):
        y_row = [
            _carry_step(h_row[i], h_row[i + 1])
            if i + 1 < width
            else _carry_step(h_row[i], 5 if right_inlet else 0)
            for i in range(width)
        ]
        v0 = _carry_step(y_row[0], 5 if port[2] else 0)
        v_row = [v0, *(_carry_step(y_row[i], y_row[i - 1]) for i in range(1, width))]
        nxt = 2 * port[3] + int(v_row[0] >= 5)
        place = 10
        for i in range(1, width):
            nxt += place * _carry_step(v_row[i - 1], v_row[i])
            place *= 10
        targets.append(nxt)
        reads.append((digits[0], h_row[0], y_row[0], v_row[0]))
    return targets[0], targets[1], (reads[0], reads[1])


def _prune_phase_graph(
    entry: set[int], width: int, ports: list[tuple[int, int, int, int]]
) -> list[set[int]]:
    rows: list[set[int]] = []
    for _ in range(32):
        current = entry
        rows = []
        for block in range(_PORT_PERIOD):
            rows.append(current)
            nxt: set[int] = set()
            for state in current:
                step = _step_aperture(state, width, ports[block])
                if step is not None:
                    nxt.add(step[0])
                    nxt.add(step[1])
            current = nxt
        restricted = entry & current
        if restricted == entry:
            break
        entry = restricted
    else:
        raise AssertionError(f"forward greatest fixed point failed at width {width}")
    for _ in range(32):
        changed = False
        for block in range(_PORT_PERIOD - 1, -1, -1):
            nxt = rows[(block + 1) % _PORT_PERIOD]
            keep = {
                state
                for state in rows[block]
                if (step := _step_aperture(state, width, ports[block])) is not None
                and (step[0] in nxt or step[1] in nxt)
            }
            if len(keep) != len(rows[block]):
                rows[block] = keep
                changed = True
        if not changed:
            return rows
    raise AssertionError(f"backward dead-end trimming failed at width {width}")


def test_shared_carry_matches_single_pass_composition() -> None:
    for left in range(10):
        for middle in range(10):
            for right in range(10):
                expected = _carry_step(
                    _carry_step(middle, left), _carry_step(right, middle)
                )
                assert (
                    relative_cell_with_carry(right, middle, int(left >= 5)) == expected
                )


def test_seed1_cut109_free_right_selector_closes_at_width_14() -> None:
    row: tuple[int, ...] = (1,)
    rows: list[tuple[int, ...]] = [row]
    for _ in range(_ANCHOR + 4 * 576):
        row = reverse_double_digits(row)
        rows.append(row)

    # Numeric C0 first occurs one tick before the width-five issuer.
    initial = [sum(d * 10**i for i, d in enumerate(r)) for r in rows[:10]]
    assert [edge_phase_of_integer(x) for x in initial] == [None] * 8 + [0, 1]
    assert initial[8:] == [1768, 17342]
    cut = [
        _complementary_digit(r, t, _PORT_COLUMN + 1)
        for t, r in enumerate(rows)
        if t >= _ANCHOR - 1
    ]
    assert cut[0] != cut[576]
    assert cut[1:-576] == cut[577:]

    ports_two_sheets = [
        (
            int(
                _complementary_digit(
                    rows[_ANCHOR + 4 * b], _ANCHOR + 4 * b, _PORT_COLUMN
                )
                >= 5
            ),
            _complementary_digit(
                rows[_ANCHOR + 4 * b + 2], _ANCHOR + 4 * b + 2, _PORT_COLUMN
            )
            % 2,
            int(
                _complementary_digit(
                    rows[_ANCHOR + 4 * b + 2], _ANCHOR + 4 * b + 2, _PORT_COLUMN
                )
                >= 5
            ),
            _complementary_digit(
                rows[_ANCHOR + 4 * b + 3], _ANCHOR + 4 * b + 3, _PORT_COLUMN
            )
            % 5,
        )
        for b in range(2 * _PORT_PERIOD)
    ]
    assert ports_two_sheets[:_PORT_PERIOD] == ports_two_sheets[_PORT_PERIOD:]
    ports = ports_two_sheets[:_PORT_PERIOD]

    entry = {digit for digit in range(10) if digit // 2 == ports[-1][3]}
    place = 10
    graphs: dict[int, list[set[int]]] = {}
    for width in range(1, 15):
        pruned = _prune_phase_graph(entry, width, ports)
        if width in (13, 14):
            graphs[width] = pruned
        if width < 14:
            entry = {
                state + digit * place for state in pruned[0] for digit in range(10)
            }
            place *= 10

    def return_map(width: int) -> dict[int, set[int]]:
        graph = graphs[width]
        mapping: dict[int, set[int]] = {}
        for start in graph[0]:
            current = {start}
            for block in range(_PORT_PERIOD):
                nxt_set = graph[(block + 1) % _PORT_PERIOD]
                nxt: set[int] = set()
                for state in current:
                    step = _step_aperture(state, width, ports[block])
                    if step is not None:
                        if step[0] in nxt_set:
                            nxt.add(step[0])
                        if step[1] in nxt_set:
                            nxt.add(step[1])
                current = nxt
            mapping[start] = current
        return mapping

    # Width 13 permits one-sheet closed paths; width 14 eliminates them.
    narrow = return_map(13)
    assert sum(state in targets for state, targets in narrow.items()) > 0

    closed = return_map(14)
    assert sum(len(bucket) for bucket in graphs[14]) == 852
    assert sum(state in targets for state, targets in closed.items()) == 0

    toggles = [
        offset
        for offset in range(14)
        if all(
            ((src // 10**offset) % 10 >= 5) != ((dst // 10**offset) % 10 >= 5)
            for src, targets in closed.items()
            for dst in targets
        )
    ]
    assert toggles
    selector = toggles[0]
    # The bit at the initial phase selects the complete 72-block emitted
    # word, even when different hidden states share that bit.
    words_by_sheet: dict[int, list[set[tuple[int, int, int, int]]]] = {
        bit: [set() for _ in range(_PORT_PERIOD)] for bit in (0, 1)
    }
    for start in closed:
        sheet = int((start // 10**selector) % 10 >= 5)
        current = {start}
        for block in range(_PORT_PERIOD):
            following = graphs[14][(block + 1) % _PORT_PERIOD]
            next_states: set[int] = set()
            for state in current:
                step = _step_aperture(state, 14, ports[block])
                if step is None:
                    continue
                for target, emitted in zip((step[0], step[1]), step[2], strict=True):
                    if target in following:
                        next_states.add(target)
                        words_by_sheet[sheet][block].add(emitted)
            current = next_states
    assert all(
        len(words) == 1 for phases in words_by_sheet.values() for words in phases
    )

    graph_words = {
        tuple(next(iter(words)) for words in phases)
        for phases in words_by_sheet.values()
    }
    assert len(graph_words) == 2
    literal_words = {
        tuple(
            tuple(
                _complementary_digit(rows[tick + phase], tick + phase, _PORT_COLUMN + 1)
                for phase in range(4)
            )
            for tick in range(start, start + 4 * _PORT_PERIOD, 4)
        )
        for start in (_ANCHOR, _ANCHOR + 4 * _PORT_PERIOD)
    }
    assert graph_words == literal_words

    # The digit starts repeating before the entire width-14 aperture
    # enters the recurrent graph. Check the actual hidden state separately.
    def literal_state(tick: int) -> int:
        return sum(
            _complementary_digit(rows[tick], tick, _PORT_COLUMN + 1 + offset)
            * 10**offset
            for offset in range(14)
        )

    graph = graphs[14]
    membership = [
        literal_state(_ANCHOR + 4 * block) in graph[block % _PORT_PERIOD]
        for block in range(576)
    ]
    assert membership == [False] * 36 + [True] * (576 - 36)
    assert literal_state(2224) == 62101672214641
    assert literal_state(2512) == 11159906944641
    assert literal_state(2512) in graph[0]
    for block, bucket in enumerate(graph):
        following = graph[(block + 1) % _PORT_PERIOD]
        for state in bucket:
            successors = _step_aperture(state, 14, ports[block])
            assert successors is not None
            assert successors[0] in following and successors[1] in following
