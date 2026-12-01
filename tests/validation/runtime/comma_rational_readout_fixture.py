"""Installed checks for a source-bound rational Entry decimal cut."""

from __future__ import annotations

import json
import os
import sys
from unittest.mock import patch

from number_compiler.sequences.comma.entry_decimal import grammar_locator_carry

from number_compiler.hashlife.tiles.tiles import TileArena
from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease


def literal_band(value: int, start: int, count: int) -> tuple[int, ...]:
    text = str(value)[::-1]
    return tuple(
        int(text[position]) if position < len(text) else 0
        for position in range(start, start + count)
    )


def independent_tie() -> None:
    calls: list[tuple[int, bool]] = []

    def remainder_at_least(threshold: int, complement: bool) -> bool:
        calls.append((threshold, complement))
        return 2 >= threshold

    def charge(_: int) -> None:
        pass

    assert (
        grammar_locator_carry(
            9,
            (0, 0),
            1,
            46,
            -6,
            2,
            remainder_at_least,
            charge_work=charge,
            charge_bits=charge,
        )
        == 4
    )
    assert calls == [(2, False)]


def check_case(index: int, value: int) -> dict[str, int]:
    owner = RankFreeCommaTerm(index, shared_cache=False)
    try:
        with (
            patch.object(
                RankFreeCommaTerm,
                "resolve_index",
                side_effect=AssertionError("rational cut built the endpoint"),
            ),
            patch.object(
                SourceCycleLease,
                "nth",
                side_effect=AssertionError("rational cut ran the endpoint writer"),
            ),
            patch.object(
                TileArena, "point", side_effect=AssertionError("tile child traversal")
            ),
            patch.object(
                TileArena, "join", side_effect=AssertionError("tile child rebuild")
            ),
        ):
            for position in (0, 1, 15, 16, 200, 400, 700, 900):
                assert owner.read_digit_band(position, 16) == literal_band(
                    value, position, 16
                )
            assert owner.read_digit_band(400, 16) == literal_band(value, 400, 16)
        counters = dict(owner.ledger.counters)
        assert counters.get("comma_decimal_rational_admissions", 0) > 0
        assert (
            counters.get("comma_decimal_rational_compact_words", 0)
            + counters.get("comma_decimal_rational_gated_words", 0)
            > 0
        )
        assert counters.get("comma_decimal_rational_threshold_reads", 0) == 0
        assert counters.get("comma_writer_completions", 0) == 0
        assert owner._value is None
        return counters
    finally:
        owner.close()
        assert owner.ledger.nodes == owner.ledger.entries == 0


def check_revocation(index: int) -> None:
    owner = RankFreeCommaTerm(index)
    try:
        owner.read_digit_band(200, 16)
        clear_process_cache()
        try:
            owner.read_digit_band(200, 16)
        except PermissionError:
            pass
        else:
            raise AssertionError("rational cut survived cache generation reset")
    finally:
        owner.close()


def main() -> None:
    assert os.environ.get("NUMBER_COMPILER_ENABLE_COMMA_RATIONAL") == "1"
    cases = json.load(sys.stdin)
    independent_tie()
    results = [check_case(int(index), int(value)) for index, value in cases]
    check_revocation(int(cases[0][0]))
    print(json.dumps(results))


if __name__ == "__main__":
    main()
