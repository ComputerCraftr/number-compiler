"""Installed checks for a source-bound rational Entry decimal cut."""

from __future__ import annotations

import json
import os
import sys
from unittest.mock import patch

from number_compiler.hashlife.tiles.tiles import TileArena
from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.sequences.comma.entry_decimal import grammar_locator_carry
from number_compiler.sequences.comma.literal_query_cut import literal_query_cut
from number_compiler.sequences.comma.native_tile_receiver import native_decimal_kernel
from number_compiler.sequences.comma.packed_entry_band import RationalBandAction
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.rational_entry_readout import RationalEntryCut
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease


def literal_band(value: int, start: int, count: int) -> tuple[int, ...]:
    text = str(value)[::-1]
    return tuple(
        int(text[position]) if position < len(text) else 0
        for position in range(start, start + count)
    )


def independent_tie() -> None:
    calls: list[tuple[int, bool]] = []

    def charge(_: int) -> None:
        pass

    source = literal_query_cut(
        1,
        1,
        1,
        2,
        46,
        max_operand_bits=64,
        charge_work=charge,
        charge_bits=charge,
    )
    assert source is not None

    def remainder_at_least(threshold: int, complement: bool) -> bool:
        calls.append((threshold, complement))
        return source.remainder_ge(threshold, complement)

    assert (
        grammar_locator_carry(
            source.quotient(),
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
            for position in (0, 1, 15, 16, 200, 400, 700, 900, 928, 929, 930):
                assert owner.read_digit_band(position, 16) == literal_band(
                    value, position, 16
                )
            gated = owner.ledger.counters["comma_decimal_rational_gated_words"]
            assert owner.read_digit_band(400, 16) == literal_band(value, 400, 16)
            assert owner.ledger.counters["comma_decimal_rational_gated_words"] == gated
            with (
                patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_NATIVE_COMMA": "0"}),
                patch.object(
                    owner,
                    "_affine_word",
                    side_effect=AssertionError("split the wide band into words"),
                ),
            ):
                for position in (0, 33, 401, 907):
                    assert owner.read_digit_band(position, 64) == literal_band(
                        value, position, 64
                    )
            assert owner.ledger.counters["comma_decimal_rational_band_reads"] == 4
            assert "comma_decimal_entry_band_builds" not in owner.ledger.counters
        counters = dict(owner.ledger.counters)
        assert counters["comma_decimal_rational_admissions"] == 1
        assert counters["comma_decimal_rational_compact_words"] > 0
        assert counters["comma_decimal_rational_gated_words"] > 0
        assert counters["comma_decimal_affine_tile_hits"] == 1
        assert counters.get("comma_decimal_rational_threshold_reads", 0) == 0
        assert counters.get("comma_writer_completions", 0) == 0
        assert vars(owner)["_value"] is None
        return counters
    finally:
        owner.close()
        assert owner.ledger.nodes == owner.ledger.entries == 0


def check_revocation(index: int, start: int = 200, count: int = 16) -> None:
    owner = RankFreeCommaTerm(index)
    try:
        owner.read_digit_band(start, count)
        clear_process_cache()
        try:
            owner.read_digit_band(start, count)
        except PermissionError:
            pass
        else:
            raise AssertionError("rational cut survived cache generation reset")
    finally:
        owner.close()


def check_native_rational_reuse(index: int, value: int) -> None:
    with patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_NATIVE_COMMA": "1"}):
        if native_decimal_kernel() is None:
            return
        owner = RankFreeCommaTerm(index, shared_cache=False)
        try:
            expected = literal_band(value, 401, 64)
            assert owner.read_digit_band(401, 64) == expected
            builds = owner.ledger.counters["comma_decimal_native_tile_builds"]
            assert owner.read_digit_band(401, 64) == expected
            assert owner.ledger.counters["comma_decimal_native_tile_builds"] == builds
            assert owner.ledger.counters["comma_decimal_native_tile_hits"] > 0
            assert "comma_decimal_rational_band_reads" not in owner.ledger.counters
        finally:
            owner.close()


def check_scope(boundary: int) -> None:
    outside = RankFreeCommaTerm(boundary - 1, shared_cache=False)
    inside = RankFreeCommaTerm(boundary, shared_cache=False)
    try:
        assert outside.read_digit_band(0, 16) == literal_band(10**929 - 18, 0, 16)
        assert outside.ledger.counters["comma_decimal_rational_refusals"] == 1
        assert "comma_decimal_rational_admissions" not in outside.ledger.counters
        assert inside.read_digit_band(0, 16) == literal_band(10**929 + 3, 0, 16)
        view: object = vars(inside)["_decimal_view"]
        assert isinstance(view, RationalEntryCut)
        object.__setattr__(view, "beta", 4)
        try:
            inside.read_digit_band(0, 16)
        except PermissionError:
            pass
        else:
            raise AssertionError("changed rational cut kept a cached word")
    finally:
        outside.close()
        inside.close()


def check_entry_upper_edge(boundary: int) -> None:
    periods = (10**929 - 180) // 460
    end = boundary + 10 * periods
    value = 10**929 + 3 + 460 * periods
    germ_value = value + 10 * (value % 10) + 1
    last = RankFreeCommaTerm(end, shared_cache=False)
    germ = RankFreeCommaTerm(end + 1, shared_cache=False)
    try:
        assert last.read_digit_band(0, 16) == literal_band(value, 0, 16)
        assert last.ledger.counters["comma_decimal_rational_admissions"] == 1
        assert germ.read_digit_band(0, 16) == literal_band(germ_value, 0, 16)
        assert germ.ledger.counters["comma_decimal_rational_refusals"] == 1
        assert "comma_decimal_rational_admissions" not in germ.ledger.counters
    finally:
        last.close()
        germ.close()


def check_source_actions(cases: list[tuple[int, int]]) -> None:
    with patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_NATIVE_COMMA": "1"}):
        for ordinal, (index, expected) in enumerate(cases):
            owner = RankFreeCommaTerm(index, shared_cache=False)
            with (
                patch.object(
                    RankFreeCommaTerm,
                    "resolve_index",
                    side_effect=AssertionError("built endpoint"),
                ),
                patch.object(
                    TileArena, "point", side_effect=AssertionError("opened child")
                ),
                patch.object(
                    TileArena, "join", side_effect=AssertionError("joined child")
                ),
            ):
                try:
                    assert owner.read_digit_band(64, 64) == literal_band(
                        expected, 64, 64
                    )
                    if ordinal == 1:
                        assert vars(owner)["_rational_band"] is None
                        assert (
                            owner.ledger.counters[
                                "comma_decimal_rational_action_checks"
                            ]
                            == 1
                        )
                        assert owner.read_digit_band(64, 64) == literal_band(
                            expected, 64, 64
                        )
                        assert (
                            owner.ledger.counters[
                                "comma_decimal_rational_action_checks"
                            ]
                            == 1
                        )
                        continue
                    action: object = vars(owner)["_rational_band"]
                    assert isinstance(action, RationalBandAction)
                    assert action.transfer == 46 * 9876543212345678
                    assert tuple(action.read(64, 64)) == literal_band(expected, 64, 64)
                    with (
                        patch.object(
                            RankFreeCommaTerm,
                            "_affine_word",
                            side_effect=AssertionError("split action into words"),
                        ),
                        patch(
                            "number_compiler.sequences.comma.rankfree_query_owner.native_decimal_kernel",
                            side_effect=AssertionError(
                                "reused interior examined native dispatch"
                            ),
                        ),
                    ):
                        for start, count in ((80, 16), (96, 16), (111, 12), (77, 1)):
                            assert owner.read_digit_band(start, count) == literal_band(
                                expected, start, count
                            )
                    assert (
                        owner.ledger.counters["comma_decimal_rational_action_hits"] == 4
                    )
                    assert action.inlet == (23 if ordinal == 0 else 4)
                    assert action.settled == 45
                    assert owner.render_decimal(max_bits=4096) == str(expected)
                    assert tuple(owner.iter_digits()) == literal_band(
                        expected, 0, len(str(expected))
                    )
                    view = action.source
                    object.__setattr__(view, "beta", view.beta + 1)
                    try:
                        owner.digit(80)
                    except PermissionError:
                        pass
                    else:
                        raise AssertionError(
                            "mutated rational source survived the action guard"
                        )
                finally:
                    owner.close()
                    assert owner.ledger.nodes == owner.ledger.entries == 0


def check_adjacent_actions(indices: list[int], boundary: int) -> None:
    for ordinal, index in enumerate(indices):
        offset = index - boundary
        expected = 10**929 + 46 * offset + 3
        owner = RankFreeCommaTerm(index, shared_cache=False)
        try:
            assert owner.read_digit_band(64, 64) == literal_band(expected, 64, 64)
            original: object = vars(owner)["_rational_band"]
            assert isinstance(original, RationalBandAction)
            if ordinal == 2:
                assert owner.read_digit_band(80, 64) == literal_band(expected, 80, 64)
                assert vars(owner)["_rational_band"] is original
                assert vars(owner)["_rational_refusal"] == 80
                continue
            assert original.inlet == (23 if ordinal == 0 else 4)
            assert original.settled == 45
            with (
                patch(
                    "number_compiler.sequences.comma.packed_entry_band._rational_action",
                    side_effect=AssertionError("rebuilt the whole aperture"),
                ),
                patch.object(
                    RankFreeCommaTerm,
                    "_affine_word",
                    side_effect=AssertionError("opened a word receiver"),
                ),
                patch(
                    "number_compiler.sequences.comma.rankfree_query_owner.native_decimal_kernel",
                    side_effect=AssertionError("opened native tile dispatch"),
                ),
            ):
                for start in (80, 96, 112, 128):
                    assert owner.read_digit_band(start, 64) == literal_band(
                        expected, start, 64
                    )
            assert owner.ledger.counters["comma_decimal_rational_action_hits"] == 4
            assert owner.ledger.counters["comma_decimal_rational_action_builds"] == 5
            assert vars(owner)["_value"] is None
            foreign = RankFreeCommaTerm(index + 10, shared_cache=False)
            try:
                foreign.read_digit_band(64, 64)
                vars(foreign)["_rational_band"] = vars(owner)["_rational_band"]
                try:
                    foreign.read_digit_band(144, 64)
                except PermissionError:
                    pass
                else:
                    raise AssertionError("foreign source preserved adjacent action")
            finally:
                foreign.close()
            final_action: object = vars(owner)["_rational_band"]
            assert isinstance(final_action, RationalBandAction)
            view = final_action.source
            object.__setattr__(view, "beta", view.beta + 1)
            try:
                owner.read_digit_band(144, 64)
            except PermissionError:
                pass
            else:
                raise AssertionError("changed source preserved adjacent action")
        finally:
            owner.close()
            assert owner.ledger.nodes == owner.ledger.entries == 0
    leased = RankFreeCommaTerm(indices[0])
    try:
        leased.read_digit_band(64, 64)
        leased.read_digit_band(80, 64)
        clear_process_cache()
        try:
            leased.read_digit_band(96, 64)
        except PermissionError:
            pass
        else:
            raise AssertionError("adjacent action survived cache generation reset")
    finally:
        leased.close()


def main() -> None:
    assert os.environ.get("NUMBER_COMPILER_ENABLE_COMMA_RATIONAL") == "1"
    requests = json.load(sys.stdin)
    cases = requests["cases"]
    independent_tie()
    results = [check_case(int(index), int(value)) for index, value in cases]
    mixed_index, mixed_value = cases[-1]
    check_native_rational_reuse(int(mixed_index), int(mixed_value))
    check_revocation(int(cases[0][0]))
    boundary = int(cases[0][0]) - 1
    check_scope(boundary)
    check_entry_upper_edge(boundary)
    check_source_actions(
        [(int(index), int(value)) for index, value in requests["actions"]]
    )
    check_adjacent_actions([int(index) for index in requests["adjacent"]], boundary)
    check_revocation(int(requests["actions"][0][0]), 64, 64)
    print(json.dumps(results))


if __name__ == "__main__":
    main()
