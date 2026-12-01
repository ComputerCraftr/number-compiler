"""The external table is an independent fixture, not a production branch oracle."""

from number_compiler.sequences.comma.source_cycle_store import (
    load_registered_source_cycle,
)
from tests.sequences.comma.support.published_prefix import published_rows


def test_complete_published_table_matches_independent_literal_children() -> None:
    release = load_registered_source_cycle(charge_work=lambda _: None)
    value = 20
    rows = published_rows()
    for expected_index, (index, expected_value) in enumerate(rows, 1):
        assert index == expected_index
        assert value == expected_value
        if index in (1, 4, 16, 32, 64, 128, 256, 512, 1024, 20000):
            actual = release.nth(
                index - 1, charge_work=lambda _: None, charge_bits=lambda _: None
            )
            assert actual == value
        children = [
            value + 10 * (value % 10) + leading
            for leading in range(1, 10)
            if str(value + 10 * (value % 10) + leading)[0] == str(leading)
        ]
        assert len(children) == 1
        value = children[0]
    assert len(rows) == 20000
