"""Independent physical controls for the reduced octal Cartier graph."""

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.cartier import (
    cartier_bit_length,
    issue_cartier,
)


def _orbit(seed: int, steps: int) -> list[int]:
    rows = [seed]
    for _ in range(steps):
        value = rows[-1]
        reversed_value = int(format(value, "o")[::-1], 8)
        rows.append(value ^ (2 * reversed_value))
    return rows


def _digits(value: int, start: int, count: int) -> tuple[int, ...]:
    return tuple(
        (value >> (3 * position)) & 7 for position in range(start, start + count)
    )


def _seam(value: int, half: int) -> str:
    word = format(value, "o").zfill(2 * half - 1)
    return word[half - 2 : half + 1]


def test_closed_graph_has_89_distinguishable_states() -> None:
    source = issue_cartier(1)
    assert source is not None
    transitions, outputs = source.transitions, source.outputs
    assert len(transitions) == len(outputs) == 89
    classes = tuple(outputs)
    while True:
        keys: dict[tuple[int, ...], int] = {}
        refined = tuple(
            keys.setdefault((outputs[i], *(classes[j] for j in successors)), len(keys))
            for i, successors in enumerate(transitions)
        )
        if len(set(classes)) == len(set(refined)):
            break
        classes = refined
    assert len(set(refined)) == 89


def test_cartier_matches_65536_independent_physical_digits() -> None:
    source = issue_cartier(1)
    assert source is not None
    ledger = ResourceLedger()
    for generation, row in enumerate(_orbit(1, 257)[2:258], start=2):
        assert source.band(generation, 0, 256, ledger) == _digits(row, 0, 256)
        assert cartier_bit_length(1, generation) == row.bit_length()
    assert ledger.counters["xor_rev8_cartier_band_digits"] == 65_536


@pytest.mark.parametrize("seed", (1, 3))
def test_startup_offsets_width_and_shifted_windows(seed: int) -> None:
    source = issue_cartier(seed)
    assert source is not None
    ledger = ResourceLedger()
    for generation, row in enumerate(_orbit(seed, 180)):
        assert source.bit_length(generation) == row.bit_length()
        for start in (0, 1, 7, 70, 179, 181):
            assert source.band(generation, start, 12, ledger) == _digits(row, start, 12)


def test_dyadic_startup_and_alternating_seams() -> None:
    rows = _orbit(1, 256)
    for exponent in range(1, 8):
        half = 1 << exponent
        before = rows[half] ^ (rows[half] << (3 * half))
        result = rows[2 * half]
        correction = before ^ result

        actual = tuple(_seam(value, half) for value in (before, correction, result))

        if exponent == 1:
            assert actual == (
                "505",
                "470",
                "175",
            )
        elif exponent % 2 == 0:
            assert actual == (
                "501",
                "162",
                "463",
            )
        else:
            assert actual == (
                "501",
                "470",
                "171",
            )


def test_astronomical_time_shares_sections_and_zero_extends() -> None:
    source = issue_cartier(1)
    assert source is not None
    ledger = ResourceLedger()
    generation = 10**100 + 23
    band = source.band(generation, 100, 64, ledger)
    assert len(band) == 64 and all(0 <= digit < 8 for digit in band)
    assert (
        ledger.counters["xor_rev8_cartier_section_transitions"]
        < 64 * generation.bit_length()
    )
    assert source.band(generation, generation - 1, 3, ledger) == (0, 0, 0)


def test_other_sources_and_invalid_queries_are_refused() -> None:
    assert issue_cartier(0) is None
    assert issue_cartier(2) is None
    assert issue_cartier(True) is None
    source = issue_cartier(1)
    assert source is not None
    with pytest.raises(ValueError):
        source.band(-1, 0, 1, ResourceLedger())
    with pytest.raises(ValueError):
        source.band(1, 0, 4097, ResourceLedger())


def test_huge_time_band_preserves_ordered_sections_after_positions_end() -> None:
    source = issue_cartier(1)
    assert source is not None
    index = (1 << 1024) + 12345
    start, count = 17, 128
    expected: list[int] = []
    for position in range(start, start + count):
        time = index - 2
        state = 0
        while time or position:
            state = source.transitions[state][2 * (time & 1) + (position & 1)]
            time >>= 1
            position >>= 1
        expected.append(source.outputs[state])
    ledger = ResourceLedger()
    assert source.band(index, start, count, ledger) == tuple(expected)
    assert ledger.counters["xor_rev8_cartier_section_transitions"] < 1025 * count


@pytest.mark.parametrize("seed", (1, 3))
@pytest.mark.parametrize("start,count", ((0, 1), (17, 128), (127, 257)))
def test_compiled_time_tail_preserves_each_section_and_work_count(
    seed: int, start: int, count: int
) -> None:
    source = issue_cartier(seed)
    assert source is not None
    index = (1 << 101) + 0x98765
    time = index + (seed == 3) - 2
    positions = list(range(start, start + count))
    states = [0] * count
    expected_work = 0
    while time or any(positions):
        active = {
            (state, position & 1)
            for state, position in zip(states, positions, strict=True)
        }
        expected_work += len(active)
        states = [
            source.transitions[state][2 * (time & 1) + (position & 1)]
            for state, position in zip(states, positions, strict=True)
        ]
        positions = [position >> 1 for position in positions]
        time >>= 1
    ledger = ResourceLedger()
    assert source.band(index, start, count, ledger) == tuple(
        source.outputs[state] for state in states
    )
    assert ledger.counters["xor_rev8_cartier_section_transitions"] == expected_work


@pytest.mark.parametrize("seed", (1, 3))
def test_hermite_cartier_contraction_matches_literal_band(seed: int) -> None:
    from number_compiler.arithmetic.polynomials.primary_jet import primary_jet_pair
    from number_compiler.sequences.xor_rev8.cartier_hermite import cartier_hermite

    source = issue_cartier(seed)
    assert source is not None
    ledger = ResourceLedger()
    scratch = ledger.register("cartier-test", "temporary_work")
    for index in (0, 1, 15, 1025, 4098, (1 << 1024) + 123456):
        for start in (0, 1, 17, max(0, index - 511), index):
            for count in (1, 17, 1024, 4096):
                expected = primary_jet_pair(
                    source.band(index, start, count, ledger), 16
                )
                assert (
                    cartier_hermite(source, index, start, count, ledger, scratch)
                    == expected
                )


def test_hermite_production_owner_does_not_open_band(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.api.query_types import Xor2Rev8TermQuery
    from number_compiler.arithmetic.polynomials.primary_jet import primary_jet_pair
    from number_compiler.sequences.xor_rev8.cartier import CartierSource
    from number_compiler.sequences.xor_rev8.term import XorRev8Term

    query = Xor2Rev8TermQuery((1 << 1024) + 123456, seed=1)
    source = issue_cartier(1)
    assert source is not None
    expected = primary_jet_pair(
        source.band(query.index, 17, 4096, ResourceLedger()), 16
    )

    def reject(*_args: object) -> None:
        pytest.fail("Hermite receiver opened physical digit band")

    monkeypatch.setattr(CartierSource, "band", reject)
    term = XorRev8Term(query, None, None)
    assert term.read_hermite_band(17, 4096) == expected
    assert term.resource_ledger.counters["xor_rev8_cartier_hermite_calls"] == 1
    assert term.resource_ledger.counters.get("xor_rev8_cartier_band_digits", 0) == 0


def test_hermite_local_separator_does_not_build_layered_graph(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.automata import pointed_cauchy
    from number_compiler.arithmetic.polynomials.primary_jet import primary_jet_pair
    from number_compiler.sequences.xor_rev8.cartier import CartierSource
    from number_compiler.sequences.xor_rev8.cartier_hermite import cartier_hermite

    source = issue_cartier(3)
    assert source is not None
    index = (1 << 1024) + 16385
    expected = primary_jet_pair(source.band(index, 17, 4096, ResourceLedger()), 16)

    def reject(*_args: object, **_kwargs: object) -> None:
        pytest.fail("local separator reopened layered graph or physical band")

    monkeypatch.setattr(pointed_cauchy, "contract_binary_faces", reject)
    monkeypatch.setattr(CartierSource, "band", reject)
    ledger = ResourceLedger()
    scratch = ledger.register("cartier-tensor", "temporary_work")
    assert cartier_hermite(source, index, 17, 4096, ledger, scratch) == expected
    assert ledger.nodes == 0
    assert ledger.counters["xor_rev8_cartier_hermite_calls"] == 1


def test_hermite_local_separator_budget_rollback() -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.sequences.xor_rev8.cartier_hermite import cartier_hermite

    source = issue_cartier(1)
    assert source is not None
    ledger = ResourceLedger(max_nodes=550)
    scratch = ledger.register("cartier-tensor-refusal", "temporary_work")
    with pytest.raises(BlockContextBudgetExceeded):
        cartier_hermite(source, 8192, 17, 4096, ledger, scratch)
    assert ledger.nodes == ledger.entries == 0
    assert ledger.counters.get("xor_rev8_cartier_hermite_calls", 0) == 0


def test_sparse_fixed_cartier_tail_is_powered() -> None:
    from number_compiler.arithmetic.polynomials.primary_jet import primary_jet_pair
    from number_compiler.sequences.xor_rev8.cartier_hermite import cartier_hermite

    source = issue_cartier(1)
    assert source is not None
    index = (1 << 4094) + 123456
    ledger = ResourceLedger()
    expected = primary_jet_pair(source.band(index, 17, 4096, ledger), 16)
    scratch = ledger.register("cartier-powered-tail", "temporary_work")
    assert cartier_hermite(source, index, 17, 4096, ledger, scratch) == expected
    assert ledger.counters["xor_rev8_cartier_hermite_work"] < 20_000
    assert ledger.nodes == ledger.entries == 0
