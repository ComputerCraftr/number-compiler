"""A fixed-pitch source equation has to check every interior digit."""

import pytest

from number_compiler.arithmetic.automata.padded_contacts import digit_word
from number_compiler.arithmetic.automata.padded_fixed_train import fixed_train_geometry
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger


def test_exact_packed_train_rejects_a_changed_unopened_column() -> None:
    first, pitch, stations = 36, 14, 8
    begin = 12
    word, station = "9876543210", "51666648"
    chart = (
        "2433"
        + "3" * (begin - 4)
        + word
        + "3" * (first - begin - len(word))
        + (station + "3" * (pitch - len(station))) * (stations - 1)
        + station
        + "3333371"
    )
    digits = digit_word(chart)
    source = int(chart[::-1])
    changed = source + 10 ** (first + 2 * pitch + len(station))
    ledger = ResourceLedger()
    owner = ledger.register("test-fixed-train", "temporary_work")
    for actual, expected in ((source, (pitch, stations)), (changed, None)):
        with LedgerReservation(ledger, owner) as scratch:
            assert (
                fixed_train_geometry(
                    digits,
                    actual,
                    begin,
                    digit_word(word),
                    first,
                    len(digits) - 4,
                    digit_word(station),
                    scratch,
                    interior_begin=4,
                    min_stations=stations,
                )
                == expected
            )
        assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 5))
def test_ordered_band_reuses_each_source_column_and_preserves_empty_controls(
    multiplier: int,
) -> None:
    from number_compiler.arithmetic.automata.padded_contacts import read_padded_band
    from number_compiler.resources.metric_keys import arithmetic_automata as keys
    from number_compiler.sequences.double_reverse.padded_collision import padded_cell
    from number_compiler.sequences.five_reverse.padded_edge import five_padded_cell

    cell = padded_cell if multiplier == 2 else five_padded_cell
    ledger = ResourceLedger()
    visits: list[int] = []

    def read(position: int) -> int:
        visits.append(position)
        return (position * 3 + 7) % 10

    def source(position: int) -> int:
        return (position * 3 + 7) % 10

    assert read_padded_band(read, 1, 11, 0, cell, ledger) == ()
    assert visits == []
    with pytest.raises(ValueError, match="monotone"):
        read_padded_band(read, 1, 11, -1, cell, ledger)
    assert visits == []
    expected = tuple(
        cell(source(i - 2), source(i - 1), source(i)) for i in range(11, 43)
    )
    assert read_padded_band(read, 1, 11, 32, cell, ledger) == expected
    assert visits == list(range(9, 43))
    assert ledger.counters[keys.REFLECTED_STRIP_CONTACT_LOCAL_CELLS] == 32
    visits.clear()
    assert read_padded_band(read, 0, 11, 3, cell, ledger) == tuple(
        source(i) for i in range(11, 14)
    )
    assert visits == [11, 12, 13]
