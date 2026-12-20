"""Absolute-index selection before temporal or spatial occurrence expansion."""

from __future__ import annotations

import json
from dataclasses import replace
from hashlib import sha256
from random import Random
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.owned_memo import OwnedMemo
from number_compiler.sequences.comma.compressed_index_source import (
    CarryMap,
    GrammarIndexQuery,
)
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.rational_entry_readout import RationalEntryCut
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease
from number_compiler.sequences.comma.source_descriptor_candidate import (
    source20_cycle_cut_from_blocks,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    RationalOrigin,
    WeightedClock,
)
from tests.sequences.comma.support import powered_index_access as access
from tests.sequences.comma.support.powered_index_cases import (
    check_powered_packet,
    issued_clock_origin,
)
from tests.validation.runtime.comma_decimal_source_cases import (
    CASES,
    cartier_case,
    repeated_motif_case,
)


def ignore(_: int) -> None:
    pass


def band(value: int, start: int, count: int) -> tuple[int, ...]:
    return tuple(value // 10 ** (start + i) % 10 for i in range(count))


def decimal_text(value: int) -> str:
    """Format a positive independent test value without interpreter digit caps."""
    parts: list[int] = []
    while value:
        value, part = divmod(value, 10**9)
        parts.append(part)
    assert parts
    return str(parts[-1]) + "".join(f"{part:09d}" for part in reversed(parts[:-1]))


def grammar(value: int) -> tuple[SLPArena, int]:
    arena = SLPArena()
    return arena, arena.word(tuple(map(int, reversed(str(value)))))


def test_powered_absolute_wraps_no_occurrence_walk(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # Independently existing certified relative Entry API supplies the origin.
    fixture = RankFreeCommaTerm(1, shared_cache=False)
    try:
        index, scale, constant = issued_clock_origin(fixture, ignore)
        # The old occurrence writer is forbidden on the default powered path.
        monkeypatch.delenv("NUMBER_COMPILER_ENABLE_COMMA_RATIONAL", raising=False)
        counts: list[int] = []
        for h in range(4):
            if h:
                index += scale * 10 ** (929 + 924 * h) + constant
            assert index.denominator == 1
            n = int(index) + 1230
            expected = 10 ** (929 + 924 * h) + 3 + 46 * 1230
            arena, root = grammar(n)
            with patch(
                "number_compiler.sequences.comma.indexed_source_cycle.source20_cycle_cut_from_blocks",
                side_effect=AssertionError("occurrence walk"),
            ):
                owner = RankFreeCommaTerm.from_index_grammar(
                    arena, root, shared_cache=False
                )
                try:
                    assert owner.read_digit_band(0, 16) == band(expected, 0, 16)
                    assert owner.read_digit_band(929 + 924 * h - 7, 16) == band(
                        expected, 929 + 924 * h - 7, 16
                    )
                    assert access.unmaterialized(owner)
                    counts.append(owner.ledger.counters["comma_index_round_decodes"])
                    assert owner.ledger.counters.get("comma_index_round_hits", 0) == 0
                    assert (
                        owner.ledger.counters["comma_weighted_locator_tree_visits"]
                        <= 11
                    )
                finally:
                    owner.close()
            assert owner.ledger.nodes == owner.ledger.entries == 0
        assert counts == [1239] * 4
    finally:
        fixture.close()


@pytest.mark.parametrize(
    "index,value",
    [(1, 20), (20_000, 1_039_404), (412987860, 19999999999)]
    + [(n, k * 10**p + c) for n, k, p, c in CASES]
    + [cartier_case(), repeated_motif_case("99991"), repeated_motif_case("987654")],
)
def test_absolute_grammar_matches_independent_source_controls(
    index: int, value: int
) -> None:
    arena, root = grammar(index)
    owner = RankFreeCommaTerm.from_index_grammar(arena, root, shared_cache=False)
    try:
        width = len(str(value))
        assert owner.width() == width
        for start in (0, 1, width // 2, width - 1, width, width + 1):
            assert owner.read_digit_band(start, 16) == band(value, start, 16)
        assert access.unmaterialized(owner)
        assert owner.ledger.counters.get("comma_writer_completions", 0) == 0
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_compressed_carry_miter() -> None:
    rng = Random(367620)
    for _ in range(100):
        arena = SLPArena()
        block = rng.randrange(100, 1000)
        count = rng.randrange(1, 31)
        root = arena.repeat(arena.word(tuple(map(int, reversed(str(block))))), count)
        n = block * (10 ** (3 * count) - 1) // 999
        ledger = ResourceLedger()
        query = GrammarIndexQuery(arena, root, ledger, ignore, ignore)
        try:
            d = rng.randrange(1, 100)
            a = rng.randrange(1, 100)
            exponent = rng.randrange(0, 3 * count + 2)
            c = rng.randrange(-10000, 10000)
            c -= (a * 10**exponent + c) % d
            origin = RationalOrigin(a, exponent, c, d)
            i = (a * 10**exponent + c) // d
            assert query.ge(origin) == (n >= i)
            m = rng.randrange(-70, 71)
            beta = rng.randrange(-500, 501)
            for _ in range(6):
                j = rng.randrange(3 * count + 10)
                assert (
                    query.signed_band(origin, m, beta, j, 16)
                    == (m * (n - i) + beta) // 10**j % 10**16
                )
        finally:
            query.close()
        assert ledger.nodes == ledger.entries == 0


def test_rational_band_preflight_covers_signed_thresholds_and_all_cuts() -> None:
    random = Random(367620)
    accepted = 0
    for _ in range(100):
        exponent = random.randrange(5, 51)
        denominator = random.randrange(1, 1000)
        numerator = random.randrange(1, 1000)
        offset = (-numerator * 10**exponent) % denominator - (
            denominator * random.randrange(0, 1000)
        )
        origin = (numerator * 10**exponent + offset) // denominator
        index = origin + random.randrange(0, 1000)
        multiplier = random.randrange(1, 100)
        beta = random.randrange(-1000, 1001)
        cut = RationalEntryCut(
            index, 1, exponent, multiplier, beta, numerator, offset, denominator
        )
        expected = 10**exponent + multiplier * (index - origin) + beta
        if expected < 0 or not cut.admits_all_band_operands():
            continue
        accepted += 1
        for start in (0, 1, 31, 32, 33, exponent // 2, exponent - 1, exponent):
            assert cut.word(
                start,
                16,
                charge_work=ignore,
                charge_bits=ignore,
                report=lambda _name, _amount: None,
            ) == band(expected, start, 16)
    assert accepted > 0
    oversized_beta = RationalEntryCut(1, 1, 10, 1, 10**100, 1, 0, 1)
    assert not oversized_beta.admits_all_band_operands()


def test_bounded_carry_retry_preserves_shared_children_and_rolls_back(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    arena = SLPArena()
    left, right = arena.word((1, 2, 5)), arena.word((6, 7, 4))
    root = arena.concat(arena.concat(left, right), arena.concat(right, left))
    ledger = ResourceLedger()
    query = GrammarIndexQuery(arena, root, ledger, ignore, ignore)
    original = OwnedMemo[int, CarryMap].__setitem__
    calls = 0

    def refuse_once(memo: OwnedMemo[int, CarryMap], key: int, value: CarryMap) -> None:
        nonlocal calls
        calls += 1
        if calls == 1:
            raise BlockContextBudgetExceeded("injected admission failure")
        original(memo, key, value)

    value = query.band(0, query.length)
    try:
        with monkeypatch.context() as patch_memo:
            patch_memo.setattr(OwnedMemo, "__setitem__", refuse_once)
            expected = (37 * value - 1) // 10**query.length
            assert query.fold(0, query.length, 37, -1) == expected
            summaries = ledger.counters["comma_index_carry_summaries"]
            assert query.fold(0, query.length, 37, -1) == expected
            assert ledger.counters["comma_index_carry_summaries"] == summaries
        assert ledger.counters["comma_index_carry_bounded_retries"] == 1
        assert ledger.account_usage(access.scratch_owner(query)) == (0, 0)

        def refuse_all(
            _memo: OwnedMemo[int, CarryMap], _key: int, _value: CarryMap
        ) -> None:
            raise BlockContextBudgetExceeded("injected retry failure")

        with monkeypatch.context() as patch_memo:
            patch_memo.setattr(OwnedMemo, "__setitem__", refuse_all)
            with pytest.raises(BlockContextBudgetExceeded, match="retry failure"):
                query.fold(0, query.length, 41, -1)
        assert len(access.carry_maps(query)) == 0
        assert ledger.account_usage(access.scratch_owner(query)) == (0, 0)
        assert (
            query.fold(0, query.length, 41, -1) == (41 * value - 1) // 10**query.length
        )
    finally:
        query.close()
    assert ledger.nodes == ledger.entries == 0


def test_failed_carry_retry_preserves_published_cut(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    index, value = repeated_motif_case("99991")
    arena, root = grammar(index)
    owner = RankFreeCommaTerm.from_index_grammar(arena, root, shared_cache=False)
    try:
        cut = access.grammar_cut(owner)
        query = access.grammar_query(owner)
        access.carry_maps(query).clear()

        def refuse(
            _memo: OwnedMemo[int, CarryMap], _key: int, _value: CarryMap
        ) -> None:
            raise BlockContextBudgetExceeded("injected carry retry failure")

        with monkeypatch.context() as patch_memo:
            patch_memo.setattr(OwnedMemo, "__setitem__", refuse)
            with pytest.raises(BlockContextBudgetExceeded, match="retry failure"):
                query.fold(0, query.length, 41, -1)
        assert len(access.carry_maps(query)) == 0
        assert owner.ledger.account_usage(access.scratch_owner(query)) == (0, 0)
        assert access.grammar_cut(owner) is cut
        assert cut.word(850, 16, charge_work=ignore, charge_bits=ignore) == band(
            value, 850, 16
        )
        assert owner.read_digit_band(850, 16) == band(value, 850, 16)
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_nonperiodic_absolute_index_without_materialization() -> None:
    arena = SLPArena()
    u, v = arena.word((5, 2, 1)), arena.word((4, 7, 6))
    for _ in range(256):
        u, v = arena.concat(u, v), arena.concat(v, u)
    with patch.object(
        SourceCycleLease, "nth", side_effect=AssertionError("endpoint writer")
    ):
        owner = RankFreeCommaTerm.from_index_grammar(arena, u, shared_cache=False)
        try:
            assert owner.width() > 2**256
            for start in (0, 3 * 2**255, owner.width() - 16):
                first = owner.read_digit_band(start, 16)
                assert first[1:] == owner.read_digit_band(start + 1, 15)
            assert owner.ledger.peak_nodes <= 131072
            assert owner.ledger.counters["comma_index_round_decodes"] == 1239
            assert access.unmaterialized(owner)
            with pytest.raises((ValueError, RuntimeError)):
                owner.materialize()
        finally:
            owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_astronomical_repeat_absolute_index() -> None:
    arena = SLPArena()
    root = arena.concat(arena.repeat(arena.terminal(0), 10**100 - 1), arena.terminal(1))
    owner = RankFreeCommaTerm.from_index_grammar(arena, root, shared_cache=False)
    try:
        assert owner.width() >= 10**100
        for start in (0, 10**99, owner.width() - 16):
            assert owner.read_digit_band(start, 16)[1:] == owner.read_digit_band(
                start + 1, 15
            )
        assert owner.ledger.counters["comma_index_round_decodes"] == 1239
        assert access.unmaterialized(owner)
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_grammar_cut_rejects_changed_coordinates_and_revocation() -> None:
    from tests.validation.runtime.comma_decimal_source_cases import N

    arena, root = grammar(N + 1230)
    owner = RankFreeCommaTerm.from_index_grammar(arena, root, shared_cache=False)
    try:
        cut = access.grammar_cut(owner)
        with pytest.raises(PermissionError):
            replace(cut, located=replace(cut.located, beta=cut.located.beta + 1))
        assert owner.read_digit_band(0, 16) == band(10**929 + 3 + 46 * 1230, 0, 16)
    finally:
        owner.close()
    with pytest.raises(PermissionError):
        cut.require_active()


def test_index_grammar_rejects_stale_or_invalid_source_and_changed_geometry() -> None:
    arena, root = grammar(123)
    ledger = ResourceLedger()
    query = GrammarIndexQuery(arena, root, ledger, ignore, ignore)
    try:
        assert query.band(0, 3) == 123
        query.root += 1
        with pytest.raises(PermissionError, match="owner binding"):
            query.band(0, 3)
    finally:
        query.close()
    assert ledger.nodes == ledger.entries == 0
    with pytest.raises(PermissionError, match="owner binding"):
        query.require_active()

    ledger = ResourceLedger()
    with pytest.raises(ValueError, match="not coherent"):
        GrammarIndexQuery(arena, len(arena.nodes), ledger, ignore, ignore)
    assert ledger.nodes == ledger.entries == 0

    # Replacing an issued SLP node invalidates the arena generation.
    arena.nodes[root] = replace(arena.nodes[root], length=arena.nodes[root].length + 1)
    with pytest.raises(ValueError, match="not coherent"):
        GrammarIndexQuery(arena, root, ledger, ignore, ignore)
    assert ledger.nodes == ledger.entries == 0


def test_weighted_publication_reuse_and_faults() -> None:
    from tests.validation.runtime.comma_decimal_source_cases import N

    arena, root = grammar(N + 1230)
    owner = RankFreeCommaTerm.from_index_grammar(arena, root, shared_cache=False)
    foreign = RankFreeCommaTerm(1, shared_cache=False)
    try:
        foreign.require_certified_public_prefix()
        owner_lease = access.lease(owner)
        foreign_lease = access.lease(foreign)
        query = access.grammar_query(owner)
        with pytest.raises(PermissionError):
            foreign_lease.grammar_cut(query, charge_work=ignore, charge_bits=ignore)
        with owner_lease.checked_index() as source:
            # This mutation test exercises the legacy tree receipt. Pin its
            # issuer mode so ambient opt-in configuration cannot return the
            # distinct CRT receipt type.
            with patch.dict(
                "os.environ", {"NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "0"}
            ):
                first = source.weighted_clock(ignore, ignore)
            assert isinstance(first, WeightedClock)
            count = owner.ledger.counters["comma_index_round_decodes"]
            assert source.weighted_clock(ignore, ignore) is first
            assert owner.ledger.counters["comma_index_round_decodes"] == count == 1239
            with patch(
                "number_compiler.sequences.comma.indexed_source_cycle.file_revision",
                return_value=None,
            ):
                with pytest.raises(PermissionError):
                    source.weighted_clock(ignore, ignore)
                with pytest.raises(PermissionError):
                    owner.read_digit_band(0, 16)
            access.set_source_clock(source, replace(first, rounds=first.rounds + 1))
            with pytest.raises(PermissionError):
                source.weighted_clock(ignore, ignore)
            access.set_source_clock(source, first)
            assert source.weighted_clock(ignore, ignore) is first
            with patch(
                "number_compiler.sequences.comma.weighted_index_locator.build_weighted_clock",
                side_effect=AssertionError("rebuilt source clock during a read"),
            ):
                access.set_source_clock(source, None)
                try:
                    with pytest.raises(PermissionError, match="has not been issued"):
                        owner.read_digit_band(0, 16)
                finally:
                    access.set_source_clock(source, first)
                assert owner.read_digit_band(0, 16)
            substitute = replace(first)
            original_seal = access.source_seal(source)
            access.set_source_clock(source, substitute)
            access.set_source_seal(
                source,
                (
                    id(substitute),
                    id(substitute.root),
                    substitute.root.action,
                    substitute.denominator,
                    substitute.geometric,
                    substitute.lower_digits,
                    substitute.upper_digits,
                    substitute.rounds,
                ),
            )
            try:
                with pytest.raises(PermissionError, match="lost its issued clock"):
                    owner.read_digit_band(0, 16)
                cut = access.grammar_cut(owner)
                access.set_cut_clock(cut, substitute)
                try:
                    with pytest.raises(PermissionError, match="source binding"):
                        owner.read_digit_band(0, 16)
                finally:
                    access.set_cut_clock(cut, first)
            finally:
                access.set_source_clock(source, first)
                access.set_source_seal(source, original_seal)
            access.source_reservation(source).close()
            with pytest.raises(PermissionError, match="reservation is stale"):
                owner.read_digit_band(0, 16)
    finally:
        foreign.close()
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0
    assert foreign.ledger.nodes == foreign.ledger.entries == 0


def test_weighted_publication_budget_refuses_and_releases() -> None:
    from tests.validation.runtime.comma_decimal_source_cases import N

    arena, root = grammar(N + 1230)
    ledger = ResourceLedger(max_nodes=131_072)
    with patch(
        "number_compiler.sequences.comma.rankfree_query_owner.ResourceLedger",
        return_value=ledger,
    ):
        with pytest.raises(
            ValueError, match="comma construction exceeds --max-comma-work"
        ):
            RankFreeCommaTerm.from_index_grammar(
                arena, root, max_work=50, shared_cache=False
            )
    assert ledger.nodes == ledger.entries == 0


def test_opt_in_literal_index_uses_same_checked_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from tests.validation.runtime.comma_decimal_source_cases import N

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "1")
    owner = RankFreeCommaTerm(N + 1230, shared_cache=False)
    try:
        assert owner.read_digit_band(0, 16) == band(10**929 + 3 + 46 * 1230, 0, 16)
        assert owner.ledger.counters["comma_crt_selected_phases"] == 1
        assert owner.ledger.counters["comma_index_round_decodes"] == 1
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_opt_in_public_cli_matches_exact_source_without_occurrence_walk(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.api.cli import main
    from tests.validation.runtime.comma_decimal_source_cases import N

    arguments = [
        "a367620",
        "--nth",
        str(N + 1230),
        "--info",
        "metrics",
        "--format",
        "json",
    ]
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "0")
    assert main(arguments, shared_cache=False) == 0
    expected = json.loads(capsys.readouterr().out)
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "1")
    with patch(
        "number_compiler.sequences.comma.indexed_source_cycle.source20_cycle_cut_from_blocks",
        side_effect=AssertionError("opened a chronological occurrence"),
    ):
        assert main(arguments, shared_cache=False) == 0
    actual = json.loads(capsys.readouterr().out)
    work = actual["info"]["metrics"]["execution_metrics"]["comma"]
    assert work["crt_selected_phases"] == 1
    rounds, cycles, _ = check_powered_packet(expected, actual)
    assert rounds == 1
    assert cycles == 0
    assert main([*arguments, "--max-comma-work", "50"], shared_cache=False) == 2
    refused = capsys.readouterr()
    refusal = json.loads(refused.out)
    assert refusal["status"] == "budget_exhausted"
    assert "comma construction exceeds --max-comma-work" in refusal["error"]["message"]


def test_opt_in_public_cli_falls_back_when_rational_operand_is_too_wide(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.api.cli import main
    from number_compiler.sequences.comma import indexed_source_cycle

    fixture = RankFreeCommaTerm(1, shared_cache=False)
    try:
        index, scale, constant = issued_clock_origin(fixture, ignore)
        for h in range(1, 5):
            index += scale * 10 ** (929 + 924 * h) + constant
        assert index.denominator == 1
        arguments = [
            "a367620",
            "--nth",
            decimal_text(int(index) + 1230),
            "--info",
            "metrics",
            "--format",
            "json",
        ]
        monkeypatch.delenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", raising=False)
        assert main(arguments, shared_cache=False) == 0
        expected = json.loads(capsys.readouterr().out)
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "1")
        with patch.object(
            indexed_source_cycle,
            "source20_cycle_cut_from_blocks",
            wraps=source20_cycle_cut_from_blocks,
        ) as fallback:
            assert main(arguments, shared_cache=False) == 0
        fallback.assert_called_once()
        actual = json.loads(capsys.readouterr().out)
        actual["info"].pop("metrics")
        expected["info"].pop("metrics")
        assert actual == expected
        assert actual["value"] == "1" + "0" * (4625 - 5) + "56583"
    finally:
        fixture.close()


@pytest.mark.parametrize(
    ("index", "value", "selected"),
    [
        (412_987_859, 19_999_999_918, False),
        (412_987_860, 19_999_999_999, True),
        (412_987_861, 20_000_000_091, True),
    ],
)
def test_opt_in_literal_origin_uses_authenticated_source_boundary(
    monkeypatch: pytest.MonkeyPatch, index: int, value: int, selected: bool
) -> None:
    """The public index is one-based and the source cut is zero-based."""
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "1")
    owner = RankFreeCommaTerm(index, shared_cache=False)
    try:
        if selected:
            with (
                patch(
                    "number_compiler.sequences.comma.indexed_source_cycle.source20_cycle_cut_from_blocks",
                    side_effect=AssertionError("legacy source walk"),
                ),
                patch(
                    "number_compiler.sequences.comma.weighted_index_locator.build_weighted_clock",
                    side_effect=AssertionError("legacy weighted clock"),
                ),
            ):
                assert owner.materialize() == value
            assert owner.ledger.counters["comma_crt_selected_phases"] == 1
            assert owner.ledger.counters["comma_index_round_decodes"] == 1
        else:
            with patch(
                "number_compiler.sequences.comma.indexed_source_cycle.IndexedSourceCycle.weighted_clock",
                side_effect=AssertionError("pre-origin clock acquisition"),
            ):
                assert owner.materialize() == value
            assert owner.ledger.counters.get("comma_crt_selected_phases", 0) == 0
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_opt_in_plain_value_below_first_wrap_never_opens_legacy_builders(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The public 10**900 value lies within the first source cycle."""
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "1")
    owner = RankFreeCommaTerm(10**900, shared_cache=False)
    try:
        with (
            patch(
                "number_compiler.sequences.comma.indexed_source_cycle.source20_cycle_cut_from_blocks",
                side_effect=AssertionError("legacy source walk"),
            ),
            patch(
                "number_compiler.sequences.comma.weighted_index_locator.build_weighted_clock",
                side_effect=AssertionError("legacy weighted clock"),
            ),
        ):
            value = owner.materialize()
        assert sha256(str(value).encode()).hexdigest() == (
            "1229914df75c655e9b2b86a771616bee4900d4683d1b99e016e28405f37387e7"
        )
        assert owner.ledger.counters["comma_index_round_decodes"] == 1
        assert owner.ledger.counters["comma_crt_selected_phases"] == 1
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_refused_contracted_clock_uses_exact_source_fallback_without_legacy_clock(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "1")
    owner = RankFreeCommaTerm(412_987_860, shared_cache=False)
    try:
        with (
            patch(
                "number_compiler.sequences.comma.crt_prepared_index.load_prepared_clock",
                side_effect=BlockContextBudgetExceeded("clock reservation refused"),
            ),
            patch(
                "number_compiler.sequences.comma.weighted_index_locator.build_weighted_clock",
                side_effect=AssertionError("legacy weighted clock"),
            ),
        ):
            assert owner.materialize() == 19_999_999_999
        with access.lease(owner).checked_index() as source:
            assert source.existing_weighted_clock() is None
        assert owner.ledger.counters.get("comma_crt_selected_phases", 0) == 0
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


@pytest.mark.parametrize("preissued", [False, True])
def test_literal_locator_failure_retires_only_its_new_clock(
    monkeypatch: pytest.MonkeyPatch, preissued: bool
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "1")
    owner = RankFreeCommaTerm(412_987_860, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        lease = access.lease(owner)
        with lease.checked_index() as source:
            existing = (
                source.weighted_clock(ignore, ignore, contracted_only=True)
                if preissued
                else None
            )
        with patch(
            "number_compiler.sequences.comma.weighted_index_locator.locate_source",
            side_effect=BlockContextBudgetExceeded("selected cut refused"),
        ):
            with pytest.raises(
                BlockContextBudgetExceeded, match="selected cut refused"
            ):
                lease.nth(412_987_859, charge_work=ignore, charge_bits=ignore)
        with lease.checked_index() as source:
            assert source.existing_weighted_clock() is existing
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_grammar_binding_rejects_replaced_equal_node_storage() -> None:
    arena, root = grammar(12345)
    query = GrammarIndexQuery(arena, root, ResourceLedger(), ignore, ignore)
    try:
        original = query.nodes
        query.nodes = tuple(list(original))
        assert query.nodes == original and query.nodes is not original
        with pytest.raises(PermissionError, match="owner binding"):
            query.require_active()
    finally:
        query.close()


def test_identical_grammar_rebinding_gets_fresh_cut_authority() -> None:
    from tests.validation.runtime.comma_decimal_source_cases import N

    bindings: list[tuple[int, int, int]] = []
    old_cut = None
    for _ in range(4):
        arena, root = grammar(N + 1230)
        owner = RankFreeCommaTerm.from_index_grammar(arena, root, shared_cache=False)
        try:
            assert owner.read_digit_band(0, 8) == band(10**929 + 3 + 46 * 1230, 0, 8)
            query = access.grammar_query(owner)
            binding = query.source_binding()
            assert binding not in bindings
            if bindings:
                assert binding[1:] == bindings[0][1:]
            bindings.append(binding)
            current = access.grammar_cut(owner)
            current.require_active()
            if old_cut is not None:
                with pytest.raises((PermissionError, ValueError)):
                    old_cut.require_active()
            old_cut = current
            assert owner.read_digit_band(0, 8) == band(10**929 + 3 + 46 * 1230, 0, 8)
        finally:
            owner.close()
        assert owner.ledger.nodes == owner.ledger.entries == 0
    assert old_cut is not None
    with pytest.raises((PermissionError, ValueError)):
        old_cut.require_active()


def test_live_grammar_snapshot_budget_and_retirement() -> None:
    arena, root = grammar(12345)
    ledger = ResourceLedger(max_nodes=512)
    query = GrammarIndexQuery(arena, root, ledger, ignore, ignore)
    try:
        before = ledger.nodes
        for start in range(25):
            assert query.band(start, 3) == 12345 // 10**start % 1000
            assert ledger.nodes == before
    finally:
        query.close()
    assert not query.nodes
    assert ledger.entries == ledger.nodes == 0
    tiny = ResourceLedger(max_nodes=15)
    with pytest.raises(BlockContextBudgetExceeded):
        GrammarIndexQuery(arena, root, tiny, ignore, ignore)
    assert tiny.entries == tiny.nodes == 0
