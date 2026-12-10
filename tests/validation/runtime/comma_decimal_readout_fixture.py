"""Check source-cycle decimal reads in an isolated installed interpreter."""

from __future__ import annotations

import json
import sys
from types import MappingProxyType
from unittest.mock import patch

from number_compiler import CommaTermQuery, NumberCompiler
from number_compiler.api.comma_term import CommaTermPayload
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)
from number_compiler.hashlife.tiles.tiles import TileArena
from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.sequences.comma import source_cycle_store
from number_compiler.sequences.comma.kernel_admission import KernelInstanceAdmission
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease


def reference_band(value: int, start: int, count: int) -> tuple[int, ...]:
    text = str(value)[::-1]
    return tuple(
        int(text[i]) if i < len(text) else 0 for i in range(start, start + count)
    )


def checked_collar(index: int, value: int) -> dict[str, int]:
    expected = str(value)
    owner = RankFreeCommaTerm(index, shared_cache=False)
    try:
        with (
            patch.object(
                RankFreeCommaTerm,
                "resolve_index",
                side_effect=AssertionError("decimal source read built its endpoint"),
            ),
            patch.object(
                SourceCycleLease,
                "nth",
                side_effect=AssertionError(
                    "decimal source read ran the endpoint writer"
                ),
            ),
            patch.object(
                TileArena, "point", side_effect=AssertionError("tile traversal")
            ),
            patch.object(
                TileArena, "join", side_effect=AssertionError("tile child rebuild")
            ),
        ):
            assert owner.width() == len(expected)
            assert owner.read_digit_band(400, 16) == reference_band(value, 400, 16)
            for position in (
                0,
                1,
                2,
                15,
                16,
                31,
                400,
                len(expected) - 1,
                len(expected),
                len(expected) + 17,
            ):
                assert owner.digit(position) == reference_band(value, position, 1)[0]
            for start in (
                0,
                1,
                15,
                16,
                31,
                400,
                len(expected) - 17,
                len(expected) - 1,
                len(expected),
                len(expected) + 17,
            ):
                assert owner.read_digit_band(start, 16) == reference_band(
                    value, start, 16
                )
            for start in range(len(expected)):
                assert owner.read_digit_band(start, 16) == reference_band(
                    value, start, 16
                )
            stream = owner.iter_digits()
            assert tuple(stream) == tuple(map(int, expected[::-1]))
            short_stream = owner.iter_digits()
            assert next(short_stream) == int(expected[-1])
            short_stream.close()
        assert vars(owner)["_value"] is None
        counters = dict(owner.ledger.counters)
        assert counters["comma_decimal_admissions"] > 0
        assert counters.get("comma_decimal_packed_bands", 0) > 0 or (
            counters.get("comma_decimal_rational_admissions", 0) > 0
            and counters.get("comma_decimal_rational_gated_words", 0) > 0
        )
        assert counters.get("comma_writer_completions", 0) == 0
        return counters
    finally:
        owner.close()
        assert owner.ledger.nodes == owner.ledger.entries == 0


def checked_mixed(index: int, value: int) -> None:
    owner = RankFreeCommaTerm(index, shared_cache=False)
    try:
        text = str(value)
        with (
            patch.object(
                RankFreeCommaTerm,
                "resolve_index",
                side_effect=AssertionError("mixed band built the full endpoint"),
            ),
            patch.object(
                SourceCycleLease,
                "nth",
                side_effect=AssertionError("mixed band ran the endpoint writer"),
            ),
            patch.object(
                TileArena, "point", side_effect=AssertionError("tile traversal")
            ),
            patch.object(
                TileArena, "join", side_effect=AssertionError("tile child rebuild")
            ),
        ):
            for start in (0, 15, 31, 212, 400, 768, len(text) - 17):
                assert owner.read_digit_band(start, 16) == reference_band(
                    value, start, 16
                )
            for start in range(len(text)):
                assert owner.read_digit_band(start, 16) == reference_band(
                    value, start, 16
                )
            assert owner.digit(len(text) + 3) == 0
        assert vars(owner)["_value"] is None
        counters = owner.ledger.counters
        assert counters.get("comma_decimal_affine_bands", 0) > 0 or (
            counters.get("comma_decimal_rational_admissions", 0) > 0
            and counters.get("comma_decimal_rational_gated_words", 0) > 0
        )
        assert owner.ledger.counters.get("comma_writer_completions", 0) == 0
        assert owner.materialize(max_bits=value.bit_length()) == value
        try:
            owner.materialize(max_bits=value.bit_length() - 1)
        except ValueError as error:
            assert "max-output-bits" in str(error)
        else:
            raise AssertionError("output bit cap admitted an oversized term")
    finally:
        owner.close()


def check_revocation(index: int, value: int) -> None:
    owner = RankFreeCommaTerm(index)
    stream = owner.iter_digits()
    try:
        assert next(stream) == int(str(value)[-1])
        clear_process_cache()
        try:
            next(stream)
        except (ValueError, PermissionError):
            pass
        else:
            raise AssertionError("stale decimal stream survived cache generation reset")
        try:
            owner.read_digit_band(400, 16)
        except PermissionError:
            pass
        else:
            raise AssertionError("stale decimal band survived cache generation reset")
    finally:
        stream.close()
        owner.close()


def check_certificate_and_budget(index: int, value: int) -> None:
    owner = RankFreeCommaTerm(index, shared_cache=False)
    try:
        assert owner.digit(0) == value % 10
        empty_releases: dict[str, KernelInstanceAdmission] = {}
        with patch.object(
            source_cycle_store, "_CYCLE_RELEASES", MappingProxyType(empty_releases)
        ):
            try:
                owner.read_digit_band(1, 16)
            except PermissionError:
                pass
            else:
                raise AssertionError("decimal hit survived release registry revocation")
    finally:
        owner.close()
    limited = RankFreeCommaTerm(index, max_work=1, shared_cache=False)
    try:
        try:
            limited.read_digit_band(0, 16)
        except (ValueError, BlockContextBudgetExceeded):
            pass
        else:
            raise AssertionError("decimal read ignored the admission work budget")
    finally:
        limited.close()


def check_public_projection(index: int, value: int) -> None:
    projected = NumberCompiler(shared_cache=False).project(CommaTermQuery(index))
    payload = projected.payload
    assert isinstance(payload, CommaTermPayload)
    owner = payload.term
    try:
        with (
            patch.object(
                RankFreeCommaTerm,
                "resolve_index",
                side_effect=AssertionError("projection built the endpoint"),
            ),
            patch.object(
                SourceCycleLease,
                "nth",
                side_effect=AssertionError("projection ran the endpoint writer"),
            ),
        ):
            assert projected.read_digit_band(400, 16) == reference_band(value, 400, 16)
            assert projected.digit(400) == reference_band(value, 400, 1)[0]
        assert vars(owner)["_value"] is None
    finally:
        owner.close()


def reference_cases(raw: object) -> list[tuple[int, int]]:
    assert is_object_list(raw)
    cases: list[tuple[int, int]] = []
    for pair in raw:
        assert is_object_list(pair) and len(pair) == 2
        index, value = pair
        assert isinstance(index, (int, str)) and isinstance(value, (int, str))
        cases.append((int(index), int(value)))
    return cases


def main() -> None:
    data = string_keyed_mapping(json.load(sys.stdin))
    assert data is not None
    collars = reference_cases(data["collars"])
    reports = [checked_collar(index, value) for index, value in collars]
    for index, value in reference_cases(data["mixed"]):
        checked_mixed(index, value)
    check_public_projection(*collars[0])
    check_certificate_and_budget(*collars[0])
    check_revocation(*collars[0])
    print(json.dumps(reports))


if __name__ == "__main__":
    main()
