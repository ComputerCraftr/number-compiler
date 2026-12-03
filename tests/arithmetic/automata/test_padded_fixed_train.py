"""A fixed-pitch source equation has to check every interior digit."""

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
