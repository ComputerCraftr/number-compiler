"""Bounded physical five-reversal receiving controls."""

import pytest

from number_compiler.api.number_api import NumberCompiler
from number_compiler.api.query_types import FiveReverseTermQuery
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.five_reverse import pointed_four_tick_digit as receiver
from number_compiler.sequences.five_reverse.source_adapter import (
    FiveReverseSource,
    FiveReverseSourceAdapter,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from tests.support.exact_integer_power import exact_integer_power


def _step(source: int) -> int:
    return 5 * int(str(source)[::-1])


def _literal_values(source: int) -> tuple[int, int]:
    middle = _step(_step(source))
    return middle, _step(_step(middle))


def _decimal_digit(value: int, position: int) -> int:
    return value // exact_integer_power(10, position) % 10


@pytest.mark.validation
def test_small_image_and_point_receiving_against_literal() -> None:
    admitted = 0
    ledger = ResourceLedger()
    owner = ledger.register("fringe-oracle", "temporary_work")
    for source in range(1, 100000):
        quotient, remainder = divmod(source, 5)
        shift = receiver.five_receiving_alignment(source)
        predecessor = int(str(quotient)[::-1])
        if remainder or _step(predecessor) != source:
            assert shift is None
            continue
        assert shift is not None
        admitted += 1
        middle, endpoint = _literal_values(source)

        expected_shift = (
            len(str(_step(source)))
            - len(str(source))
            + len(str(_step(middle)))
            - len(str(middle))
        )
        assert shift == expected_shift
        assert receiver.five_four_tick_digit(digits_lsd(source, 10, 5)) == (
            _decimal_digit(endpoint, 2 + shift)
        )
        for position in range(len(str(endpoint))):
            assert receiver.pointed_four_tick_digit(
                source, position, ledger, owner
            ) == (_decimal_digit(endpoint, position))
    ledger.mark_disposed(owner)
    assert admitted == 18000


@pytest.mark.parametrize(
    ("source", "shift"),
    ((123456789110, 0), (123456789310, -1), (123456789140, -1), (123456789340, 0)),
)
def test_source_owned_receiving_before_endpoint(
    source: int, shift: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    assert receiver.five_receiving_alignment(source) == shift
    expected = _literal_values(source)[1]

    def forbidden(_owner: FiveReverseTerm) -> int:
        raise AssertionError(
            "strict-interior demand materialized the complete endpoint"
        )

    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", forbidden)
    compiler = NumberCompiler()
    try:
        query = FiveReverseTermQuery(4, seed=source)
        for center in range(2, len(str(source)) - 2):
            assert compiler.project_digit(query, center + shift) == _decimal_digit(
                expected, center + shift
            )
    finally:
        compiler.clear_powered_cache()


@pytest.mark.parametrize(
    ("source", "position", "present", "digit"),
    (
        (2000010, 7, False, 0),
        (1500010, 7, True, 3),
        (123456789110, 0, True, 0),
        (2200010, 6, True, 2),
        (2210010, 6, False, 0),
    ),
)
def test_fringe_keeps_physical_presence_separate(
    source: int,
    position: int,
    present: bool,
    digit: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    endpoint = _literal_values(source)[1]
    assert (position < len(str(endpoint))) is present
    assert _decimal_digit(endpoint, position) == digit

    def forbidden(_owner: FiveReverseTerm) -> int:
        raise AssertionError("fringe demand materialized the complete endpoint")

    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", forbidden)
    with FiveReverseTerm(source, 4) as term:
        assert term.digit(position) == digit


def test_exact_nonimage_far_coordinate_and_tight_budget(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_cells: tuple[int, ...]) -> int:
        raise AssertionError("unadmitted source consumed the receiving table")

    monkeypatch.setattr(receiver, "five_four_tick_digit", forbidden)
    for source, position, bits in (
        (123456789110, 20, 4096),
        (123456789100, 4, 4096),
        (123456789110, 4, 42),
    ):
        with FiveReverseTerm(source, 4, max_state_bits=bits) as term:
            assert term.digit(position) == _decimal_digit(
                _literal_values(source)[1], position
            )
    with FiveReverseTerm(123456789110, 4, max_state_bits=37) as term:
        with pytest.raises(BlockContextBudgetExceeded, match="next state"):
            term.digit(4)


def test_foreign_source_and_changed_binding_fail_closed() -> None:
    with FiveReverseTerm(123456789110, 4) as term:
        issuer = ArenaToken("five-reversal-test")
        source = FiveReverseSource(issuer, term.seed)
        adapter = FiveReverseSourceAdapter(term, term.resource_ledger, source, issuer)
        foreign = FiveReverseSource(issuer, term.seed)
        with pytest.raises(ValueError, match="foreign"):
            adapter.pointed_digit(foreign, 4, 0)
        term.seed = 123456789310
        with pytest.raises(ValueError, match="binding"):
            term.digit(4)


@pytest.mark.parametrize("bounded", (False, True))
def test_one_point_is_retained_after_success_and_released(
    bounded: bool,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = 123456789110
    term = FiveReverseTerm(
        source,
        4,
        max_context_nodes=10000 if bounded else None,
        max_cache_entries=20000 if bounded else None,
    )
    ledger = term.resource_ledger
    scratch = next(
        owner.owner for owner in ledger.inventory() if owner.role == "temporary_work"
    )
    reserve = ResourceLedger.reserve

    def cancel_publication(
        owner_ledger: ResourceLedger, owner: int, entries: int = 0, nodes: int = 0
    ) -> None:
        if owner_ledger is ledger and (entries, nodes) == (1, 3):
            raise InterruptedError("pointed publication cancelled")
        reserve(owner_ledger, owner, entries, nodes)

    with term:
        with monkeypatch.context() as patch:
            patch.setattr(ResourceLedger, "reserve", cancel_publication)
            with pytest.raises(InterruptedError, match="pointed publication"):
                term.digit(4)
        assert ledger.account_usage(scratch) == (0, 0)

        endpoint = _literal_values(source)[1]
        assert term.digit(4) == _decimal_digit(endpoint, 4)
        assert term.digit(5) == _decimal_digit(endpoint, 5)
        assert ledger.account_usage(scratch) == (1, 3)

        def forbid_decode(*_args: object) -> int:
            raise AssertionError("a retained coordinate reopened the source")

        monkeypatch.setattr(receiver, "pointed_four_tick_digit", forbid_decode)
        if bounded:
            ledger.max_nodes = ledger.nodes
            ledger.max_cache_entries = ledger.entries
        usage = (ledger.entries, ledger.nodes, ledger.peak_entries, ledger.peak_nodes)
        assert term.digit(4) == _decimal_digit(endpoint, 4)
        assert (
            ledger.entries,
            ledger.nodes,
            ledger.peak_entries,
            ledger.peak_nodes,
        ) == usage
        if bounded:
            ledger.max_cache_entries = ledger.entries - 1
            with pytest.raises(BlockContextBudgetExceeded):
                term.digit(4)
            ledger.max_cache_entries = ledger.entries
            ledger.max_nodes = ledger.nodes - 1
            with pytest.raises(BlockContextBudgetExceeded):
                term.digit(4)
            ledger.max_nodes = ledger.nodes
        term.seed = 123456789310
        with pytest.raises(ValueError, match="binding"):
            term.digit(4)
    assert ledger.account_usage(scratch) == (0, 0)
    assert ledger.account_status(scratch).disposed


def test_bounded_point_scratch_refusal_keeps_no_partial_receipt(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source_value = 123456789110
    with FiveReverseTerm(
        source_value, 4, max_context_nodes=10000, max_cache_entries=16
    ) as term:
        ledger = term.resource_ledger
        issuer = ArenaToken("five-bounded-point")
        source = FiveReverseSource(issuer, source_value)
        adapter = FiveReverseSourceAdapter(term, ledger, source, issuer)
        scratch = ledger.register("five-bounded-point-scratch", "temporary_work")
        before = (ledger.entries, ledger.nodes)

        def forbidden(_cells: tuple[int, ...]) -> int:
            pytest.fail("refused point reached the receiving action")

        monkeypatch.setattr(receiver, "five_four_tick_digit", forbidden)
        assert adapter.pointed_digit(source, 4, scratch) is None
        assert (ledger.entries, ledger.nodes) == before
        assert ledger.account_usage(scratch) == (0, 0)
        adapter.release_readouts(scratch)
        ledger.mark_disposed(scratch)
    assert ledger.entries == ledger.nodes == 0


@pytest.mark.parametrize("count", (1, 2))
def test_point_scratch_refusal_uses_the_exact_endpoint(
    count: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = 123456789110
    endpoint = _literal_values(source)[1]
    expected = tuple(_decimal_digit(endpoint, 4 + offset) for offset in range(count))

    def refuse(*_args: object, **_kwargs: object) -> int:
        raise BlockContextBudgetExceeded("injected point scratch refusal")

    monkeypatch.setattr(receiver, "pointed_four_tick_digit", refuse)
    with FiveReverseTerm(
        source, 4, max_context_nodes=10000, max_cache_entries=20000
    ) as term:
        assert term.read_digit_band(4, count) == expected
        assert term.has_cached_endpoint()
