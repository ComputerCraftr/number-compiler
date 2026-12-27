"""Physical checks for the two admitted phases of the five-reversal train."""

from dataclasses import replace
from itertools import product
from typing import Never

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.five_reverse.padded_edge import (
    five_padded_cell,
    five_stage_port,
    join_five_stage_ports,
)
from number_compiler.sequences.five_reverse.padded_train import FivePaddedTrain
from number_compiler.sequences.five_reverse.source_adapter import (
    FiveReverseSourceAdapter,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from tests.support.private_attributes import (
    private_test_attribute,
    set_private_test_attribute,
)


def _source(gap: int = 0, pitch: int = 259, high: str = "1") -> str:
    return (
        "512966670"
        + "3" * 691
        + "2970"
        + "3" * gap
        + ("84615" + "3" * (pitch - 5)) * 2
        + "84615"
        + "3" * 200
        + high
    )


def _literal(seed: int, ticks: int) -> tuple[tuple[int, ...], int]:
    origin = 0
    for _ in range(ticks // 2):
        odd = 5 * int(str(seed)[::-1])
        origin += len(str(seed)) + 1 - len(str(odd))
        seed = 5 * int(str(odd)[::-1])
    return tuple(map(int, str(seed)[::-1])), origin


def _forbid(*args: object, **kwargs: object) -> Never:
    pytest.fail("the protected band executed a full row")


def test_joined_stage_ports_retain_both_carries_and_physical_offset() -> None:
    for a, b, c in product(range(10), repeat=3):
        left, right = five_stage_port(a, b), five_stage_port(b, c)
        joined = join_five_stage_ports(left, right)
        assert left.inlet == b // 2
        assert left.outlet == a // 2
        assert right.inlet == c // 2
        assert right.outlet == b // 2
        assert joined.second_inlet == left.digit // 2
        assert joined.second_outlet == right.digit // 2
        assert joined.digit == five_padded_cell(a, b, c)


def test_first_stage_ports_match_literal_reversed_multiplication() -> None:
    for seed in range(1, 10_000):
        source = tuple(map(int, reversed(str(seed))))
        literal = 5 * int(str(seed)[::-1])
        for position, digit in enumerate(source):
            next_digit = source[position + 1] if position + 1 < len(source) else 0
            port = five_stage_port(digit, next_digit)
            output_position = len(source) - 1 - position
            assert port.digit == literal // 10**output_position % 10
            assert port.inlet == next_digit // 2
            assert port.outlet == digit // 2


def test_join_rejects_different_physical_seam_with_equal_stage_digit() -> None:
    left = five_stage_port(1, 4)
    proper = five_stage_port(4, 9)
    foreign = five_stage_port(2, 9)
    assert proper.digit == foreign.digit
    assert join_five_stage_ports(left, proper).digit == 3
    with pytest.raises(ValueError, match="stage seam"):
        join_five_stage_ports(left, foreign)
    with pytest.raises(ValueError, match="stage seam"):
        join_five_stage_ports(left, proper._replace(outlet=0))


@pytest.mark.parametrize(("gap", "high"), ((0, "1"), (2, "8")))
def test_physical_train_preserves_the_trim_and_second_contact(
    gap: int, high: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = int(_source(gap, high=high)[::-1])
    first = 704 + gap
    second = first + 259
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
    for block, raw in (
        (4, first - 5),
        (6, first - 5),
        (65 + gap // 2, second - 6),
        (71 + gap // 2, second - 6),
        (137, second + 253),
    ):
        # Test full four-tick blocks and their intervening two-tick trim.
        for ticks in (4 * block, 4 * block + 2):
            digits, origin = _literal(seed, ticks)
            start = raw - origin
            with FiveReverseTerm(seed, ticks, max_state_bits=8000) as term:
                assert term.read_digit_band(start, 32) == digits[start : start + 32]
                assert term.digit(start + 8) == digits[start + 8]
                work = term.resource_ledger.counters
                assert work["reflected_strip_contact_admissions"] == 1
                assert work["reflected_strip_stage_checks"] == 12
                assert work["reflected_strip_contact_band_hits"] == 1
                assert work["reflected_strip_contact_digit_hits"] == 1


def test_wrong_stage_seam_refuses_publication_and_releases_scratch(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.five_reverse import padded_edge

    join = padded_edge.join_five_stage_ports

    def changed_seam(
        left: padded_edge.FiveStagePort, right: padded_edge.FiveStagePort
    ) -> padded_edge.FivePairedStage:
        # Parity stays fixed, so the emitted intermediate digit is unchanged.
        foreign = right._replace(left=(right.left + 2) % 10)
        return join(left, foreign)

    monkeypatch.setattr(padded_edge, "join_five_stage_ports", changed_seam)
    with FiveReverseTerm(int(_source()[::-1]), 24, max_state_bits=8000) as term:
        before = term.resource_ledger.nodes, term.resource_ledger.entries
        with pytest.raises(ValueError, match="stage seam"):
            term.read_digit_band(700, 32)
        assert (term.resource_ledger.nodes, term.resource_ledger.entries) == before
        assert term.resource_ledger.counters["reflected_strip_stage_checks"] == 1


def test_source_owned_ordered_stage_readout_uses_real_train(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = int(_source()[::-1])
    digits, origin = _literal(seed, 26)
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
    with FiveReverseTerm(seed, 26, max_state_bits=8000) as term:
        band = term.read_ordered_train_band(700 - origin, 32)
        assert band is not None
        assert band.pairs == 13
        assert band.raw_start == 700
        assert (
            tuple(stage.digit for stage in band.stages)
            == digits[700 - origin : 732 - origin]
        )
        assert (
            term.resource_ledger.counters["reflected_strip_ordered_stage_cells"] == 32
        )
        assert term.resource_ledger.counters["reflected_strip_contact_admissions"] == 1
    with FiveReverseTerm(seed, 24, max_state_bits=8000) as term:
        assert term.read_ordered_train_band(700, 2) is None
    with FiveReverseTerm(seed, 25, max_state_bits=8000) as term:
        assert term.read_ordered_train_band(700, 2) is None
    changed = int(_source().replace("2970", "2960", 1)[::-1])
    with FiveReverseTerm(changed, 26, max_state_bits=8000) as term:
        assert term.read_ordered_train_band(700, 2) is None
        assert not term.resource_ledger.counters.get(
            "reflected_strip_ordered_stage_cells"
        )


def test_ordered_stage_precharges_before_read_and_checks_owner_binding(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from dataclasses import replace

    from number_compiler.arithmetic.automata.padded_contacts import PaddedTrainLaw
    from number_compiler.resources.ledger import ResourceLedger

    seed = int(_source()[::-1])
    _, origin = _literal(seed, 26)
    with (
        FiveReverseTerm(seed, 26, max_state_bits=8000) as term,
        FiveReverseTerm(seed, 26, max_state_bits=8000) as foreign,
    ):
        band = term.read_ordered_train_band(700 - origin, 32)
        assert band is not None and band.origin == origin and band.raw_start == 700
        adapter = private_test_attribute(term, "_adapter")
        assert isinstance(adapter, FiveReverseSourceAdapter)
        train = private_test_attribute(adapter, "_train")
        assert isinstance(train, FivePaddedTrain)
        other = private_test_attribute(foreign, "_adapter")
        assert isinstance(other, FiveReverseSourceAdapter)
        set_private_test_attribute(
            adapter, "_train", replace(train, source=other.source)
        )
        with pytest.raises(ValueError, match="another source"):
            term.read_ordered_train_band(700 - origin, 1)
        set_private_test_attribute(adapter, "_train", train)
        binding = private_test_attribute(adapter, "_train_binding")
        set_private_test_attribute(adapter, "_train_binding", ())
        with pytest.raises(ValueError, match="binding changed"):
            term.read_ordered_train_band(700 - origin, 1)
        set_private_test_attribute(adapter, "_train_binding", binding)

        def forbidden(*_args: object, **_kwargs: object) -> Never:
            pytest.fail("reader started before its reservation")

        monkeypatch.setattr(PaddedTrainLaw, "reader", forbidden)
        ledger = ResourceLedger(max_nodes=8 * 32 + 159, max_cache_entries=1000)
        scratch = ledger.register("ordered-stage-test", "observer-scratch")
        assert train.read_stages(700 - origin, 32, 13, ledger, scratch) is None
        assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    "word",
    (
        _source(1),
        _source(3),
        _source(pitch=258),
        "6" + _source()[1:],
        _source().replace("2970", "2960", 1),
        _source().replace("84615", "8415", 1),
        _source()[:-2] + "91",
    ),
    ids=("gap-1", "gap-3", "pitch", "trim", "mover", "bare-emitter", "tail"),
)
def test_nonclosing_train_seams_use_literal_fallback(word: str) -> None:
    seed = int(word[::-1])
    digits, origin = _literal(seed, 24)
    start = 700 - origin
    with FiveReverseTerm(seed, 24, max_state_bits=8000) as term:
        assert term.read_digit_band(start, 32) == digits[start : start + 32]
        assert not term.resource_ledger.counters.get(
            "reflected_strip_contact_admissions"
        )


def test_receiving_cone_and_foreign_train_are_rejected() -> None:
    seed = int(_source()[::-1])
    digits, _ = _literal(seed, 24)
    with (
        FiveReverseTerm(seed, 24, max_state_bits=8000) as term,
        FiveReverseTerm(seed, 24, max_state_bits=8000) as foreign,
    ):
        assert term.read_digit_band(0, 4) == digits[:4]
        assert not term.resource_ledger.counters.get(
            "reflected_strip_contact_band_hits"
        )
        assert foreign.read_digit_band(700, 8) == digits[700:708]
        adapter = private_test_attribute(foreign, "_adapter")
        assert isinstance(adapter, FiveReverseSourceAdapter)
        receipt = private_test_attribute(adapter, "_train")
        assert isinstance(receipt, FivePaddedTrain)
        source_adapter = private_test_attribute(term, "_adapter")
        assert isinstance(source_adapter, FiveReverseSourceAdapter)
        set_private_test_attribute(
            adapter, "_train", replace(receipt, source=source_adapter.source)
        )
        try:
            with pytest.raises(ValueError, match="another source"):
                foreign.read_digit_band(701, 7)
        finally:
            set_private_test_attribute(adapter, "_train", receipt)


def test_physical_bit_limit_is_checked_before_the_band_is_issued() -> None:
    seed = int(_source()[::-1])
    with FiveReverseTerm(seed, 24, max_state_bits=seed.bit_length()) as term:
        with pytest.raises(BlockContextBudgetExceeded, match="next state"):
            term.read_digit_band(700, 32)
        assert not term.resource_ledger.counters.get(
            "reflected_strip_contact_admissions"
        )


def test_physical_train_band_reads_each_ordered_inlet_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.automata.padded_contacts import PaddedTrainLaw
    from tests.support.padded_source_reads import (
        assert_ordered_band,
        record_padded_reads,
    )

    seed = int(_source()[::-1])
    ticks, count = 26, 32
    expected, origin = _literal(seed, ticks)
    start = 700 - origin
    visits = record_padded_reads(monkeypatch, PaddedTrainLaw, "reader")
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    with FiveReverseTerm(seed, ticks, max_state_bits=8000) as term:
        assert_ordered_band(term, expected, start, count, visits)


@pytest.mark.parametrize("clearance", (23, 24, 25))
def test_source_issued_wake_requires_full_physical_clearance(clearance: int) -> None:
    seed = int(("512966670" + "3" * clearance + "111")[::-1])
    expected, _origin = _literal(seed, 24)
    with FiveReverseTerm(seed, 24, max_state_bits=4096) as term:
        assert term.read_digit_band(0, 25) == expected[:25]
        counters = term.resource_ledger.counters
        assert counters.get("reflected_strip_wake_band_hits", 0) == int(clearance == 25)
        assert counters.get("reflected_strip_wake_admissions", 0) == int(
            clearance == 25
        )
        assert counters.get("five_reverse_portable_attempted_ticks", 0) == (
            0 if clearance == 25 else 24
        )
        assert counters["reflected_strip_contact_packed_digits"] == len(str(seed))
        if clearance == 23:
            assert expected[24] == 5
        if clearance == 25:
            assert counters["reflected_strip_wake_source_digits"] == 34
            assert term.digit(25) == expected[25] == 3
            assert counters["reflected_strip_wake_digit_hits"] == 1


@pytest.mark.parametrize("pairs", range(8, 19))
def test_source_issued_wake_phases_preserve_every_proved_digit(pairs: int) -> None:
    from number_compiler.sequences.five_reverse.padded_edge import (
        FIVE_PADDED_EDGE_PHASES,
        FIVE_PADDED_WAKE,
    )

    seed = int(("512966670" + "3" * (2 * pairs + 1) + "111")[::-1])
    expected, _origin = _literal(seed, 2 * pairs)
    count = (
        len(FIVE_PADDED_EDGE_PHASES[pairs % 6])
        + len(FIVE_PADDED_WAKE) * (pairs // 6)
        + 1
    )
    with FiveReverseTerm(seed, 2 * pairs, max_state_bits=4096) as term:
        assert term.read_digit_band(0, count) == expected[:count]
        assert term.resource_ledger.counters["reflected_strip_wake_band_hits"] == 1
        assert not term.resource_ledger.counters.get(
            "five_reverse_portable_attempted_ticks"
        )


def test_wake_output_beyond_sentinel_uses_exact_fallback() -> None:
    seed = int(("512966670" + "3" * 25 + "111")[::-1])
    expected, _origin = _literal(seed, 24)
    with FiveReverseTerm(seed, 24, max_state_bits=4096) as term:
        assert term.read_digit_band(0, 27) == expected[:27]
        assert term.resource_ledger.counters["reflected_strip_wake_admissions"] == 1
        assert not term.resource_ledger.counters.get("reflected_strip_wake_band_hits")
        assert (
            term.resource_ledger.counters["five_reverse_portable_attempted_ticks"] == 24
        )


def test_wake_rejects_a_changed_clearance_digit_and_changed_binding() -> None:
    from number_compiler.sequences.five_reverse.padded_train import FivePaddedWake

    word = "512966670" + "3" * 25 + "111"
    changed = word[:20] + "4" + word[21:]
    seed = int(changed[::-1])
    expected, _origin = _literal(seed, 24)
    with FiveReverseTerm(seed, 24, max_state_bits=4096) as term:
        assert term.read_digit_band(0, 25) == expected[:25]
        assert not term.resource_ledger.counters.get("reflected_strip_wake_admissions")
        assert (
            term.resource_ledger.counters["five_reverse_portable_attempted_ticks"] == 24
        )

    seed = int(word[::-1])
    with FiveReverseTerm(seed, 24, max_state_bits=4096) as term:
        term.read_digit_band(0, 25)
        adapter = private_test_attribute(term, "_adapter")
        receipt = private_test_attribute(adapter, "_train")
        assert isinstance(receipt, FivePaddedWake)
        set_private_test_attribute(adapter, "_train", replace(receipt, clearance=26))
        try:
            with pytest.raises(ValueError, match="binding changed"):
                term.read_digit_band(0, 25)
        finally:
            set_private_test_attribute(adapter, "_train", receipt)


def test_wake_rechecks_both_source_faces_crop_and_horizon() -> None:
    from number_compiler.sequences.five_reverse.padded_edge import five_padded_origin
    from number_compiler.sequences.five_reverse.padded_train import FivePaddedWake

    seed = int(("512966670" + "3" * 25 + "111")[::-1])
    expected, _ = _literal(seed, 24)
    with FiveReverseTerm(seed, 24, max_steps=24, max_state_bits=4096) as term:
        assert term.read_digit_band(0, 25) == expected[:25]
        adapter = private_test_attribute(term, "_adapter")
        receipt = private_test_attribute(adapter, "_train")
        binding = private_test_attribute(adapter, "_train_binding")
        assert isinstance(receipt, FivePaddedWake)
        guard = receipt.guard
        assert guard.source_width == len(str(seed))
        assert guard.high_digit == 1
        assert guard.first_unproved == len("512966670") + 25
        assert guard.crop == five_padded_origin(12)
        assert guard.clock.physical_ticks == 24
        variants = (
            replace(receipt, guard=replace(guard, source_width=guard.first_unproved)),
            replace(receipt, guard=replace(guard, high_digit=0)),
            replace(receipt, guard=replace(guard, crop=guard.crop + 1)),
            replace(receipt, guard=replace(guard, output_limit=guard.output_limit + 1)),
            replace(
                receipt,
                clearance=24,
                guard=replace(guard, first_unproved=guard.first_unproved - 1),
            ),
        )
        try:
            for altered in variants:
                set_private_test_attribute(adapter, "_train", altered)
                set_private_test_attribute(adapter, "_train_binding", altered.binding())
                with pytest.raises(ValueError, match="physical guard changed"):
                    term.read_digit_band(0, 25)
        finally:
            set_private_test_attribute(adapter, "_train", receipt)
            set_private_test_attribute(adapter, "_train_binding", binding)


def test_wake_return_needs_the_retained_high_face() -> None:
    from number_compiler.sequences.five_reverse.padded_train import FivePaddedWake

    suffix = ("512966670" + "3" * 25)[::-1]
    seeds = tuple(int(high + suffix) for high in ("1110" + "1" * 96, "1119" + "1" * 96))
    left, right = seeds
    assert len(str(left)) == len(str(right)) == 134
    assert str(left)[:3] == str(right)[:3] == "111"
    assert left % 1000 == right % 1000 and left % 45 == right % 45 == 0

    first = tuple(_literal(seed, 12)[0] for seed in seeds)
    final = tuple(_literal(seed, 24)[0] for seed in seeds)
    assert len(first[0]) == len(first[1]) == 138
    assert first[0][:17] == first[1][:17]
    assert tuple(reversed(first[0][-3:])) == (7, 2, 8)
    assert tuple(reversed(first[1][-3:])) == (7, 2, 7)
    assert tuple(map(len, final)) == (142, 141)
    assert final[0][:26] == final[1][:26]

    guards: list[tuple[object, ...]] = []
    for seed, expected in zip(seeds, final, strict=True):
        with FiveReverseTerm(seed, 24, max_steps=24, max_state_bits=4096) as term:
            assert term.read_digit_band(0, 26) == expected[:26]
            receipt = private_test_attribute(
                private_test_attribute(term, "_adapter"), "_train"
            )
            assert isinstance(receipt, FivePaddedWake)
            assert receipt.source.seed == seed
            guards.append(receipt.guard.binding())
            assert term.resource_ledger.counters["reflected_strip_wake_admissions"] == 1
    assert guards[0] == guards[1]


def _assert_wake_budget_refusal(cap: str) -> None:
    seed = int(("512966670" + "3" * 25 + "111")[::-1])
    with FiveReverseTerm(
        seed,
        24,
        max_state_bits=seed.bit_length() if cap == "state" else 4096,
        max_context_nodes=100 if cap == "nodes" else None,
        max_cache_entries=10 if cap == "entries" else None,
    ) as term:
        with pytest.raises(BlockContextBudgetExceeded):
            term.read_digit_band(0, 25)
        assert not term.resource_ledger.counters.get("reflected_strip_wake_admissions")


@pytest.mark.parametrize("cap", ("state", "nodes", "entries"))
def test_wake_preserves_preexisting_resource_refusals(cap: str) -> None:
    _assert_wake_budget_refusal(cap)


def _native_wake_test_query(
    decimal: str,
    edge: bytes,
    phase: bytes,
    wake: bytes,
    pairs: int,
    start: int,
    count: int,
) -> tuple[bytes, int, tuple[int, ...] | None, int]:
    digits = bytes(int(digit) for digit in reversed(decimal))
    mover = len(edge)
    while mover < len(digits) - 1 and digits[mover] == 3:
        mover += 1
    output = phase + wake * (pairs // 6) + b"\x03"
    band = (
        tuple(output[start : start + count])
        if (
            mover - len(edge) >= 2 * pairs + 1
            and len(digits) - 1 - mover < 4
            and start + count <= len(output)
        )
        else None
    )
    return digits, mover, band, len(digits)


@pytest.mark.parametrize("clearance", (23, 24, 25))
def test_native_wake_reuses_source_scan_and_preserves_clearance(
    clearance: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    from types import SimpleNamespace

    from number_compiler.sequences.five_reverse import native_wake, padded_train

    calls: list[int] = []

    def query(
        decimal: str,
        edge: bytes,
        phase: bytes,
        wake: bytes,
        pairs: int,
        start: int,
        count: int,
    ) -> tuple[bytes, int, tuple[int, ...] | None, int]:
        calls.append(len(decimal))
        return _native_wake_test_query(decimal, edge, phase, wake, pairs, start, count)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "1")
    monkeypatch.setattr(
        native_wake,
        "reflected_multiply_module",
        lambda: SimpleNamespace(five_wake_query=query),
    )
    if clearance == 25:
        monkeypatch.setattr(padded_train, "background_end", _forbid)
        monkeypatch.setattr(padded_train, "digit_word", _forbid)
    seed = int(("512966670" + "3" * clearance + "111")[::-1])
    expected, _origin = _literal(seed, 24)
    with FiveReverseTerm(seed, 24, max_state_bits=4096) as term:
        assert term.read_digit_band(0, 25) == expected[:25]
        counters = term.resource_ledger.counters
        assert calls == ([len(str(seed))] if clearance == 25 else [])
        assert counters["reflected_strip_wake_native_precheck_digits"] == 1
        assert counters.get("reflected_strip_wake_native_calls", 0) == int(
            clearance == 25
        )
        if clearance == 25:
            assert counters["reflected_strip_wake_native_source_digits"] == len(
                str(seed)
            )
            assert counters["reflected_strip_wake_native_decimal_digits"] == len(
                str(seed)
            )
        assert counters.get("reflected_strip_wake_native_band_hits", 0) == int(
            clearance == 25
        )


@pytest.mark.parametrize(
    "packet",
    (
        (b"", 1, (3,), 38),
        (bytes((5, 1, 2, 9, 6, 6, 6, 7, 0)) + b"\x03" * 28 + b"\x01", 34, (10,), 38),
        (bytes((5, 1, 2, 9, 6, 6, 6, 7, 0)) + b"\x03" * 28 + b"\x01", 34, (3,), 37),
    ),
)
def test_native_wake_rejects_malformed_packet(
    packet: tuple[object, object, object, object], monkeypatch: pytest.MonkeyPatch
) -> None:
    from types import SimpleNamespace

    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.five_reverse import native_wake

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "1")

    def malformed(*_args: object) -> tuple[object, object, object, object]:
        return packet

    monkeypatch.setattr(
        native_wake,
        "reflected_multiply_module",
        lambda: SimpleNamespace(five_wake_query=malformed),
    )
    with pytest.raises(ValueError, match="native five wake packet"):
        native_wake.native_wake_query(
            "111" + "3" * 26 + "076669215", 12, 0, 1, ResourceLedger()
        )


@pytest.mark.parametrize("cap", ("state", "nodes", "entries"))
def test_native_wake_keeps_budget_refusal_before_entry(
    cap: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    from types import SimpleNamespace

    from number_compiler.sequences.five_reverse import native_wake

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "1")
    monkeypatch.setattr(
        native_wake,
        "reflected_multiply_module",
        lambda: SimpleNamespace(five_wake_query=_forbid),
    )
    _assert_wake_budget_refusal(cap)


def test_native_wake_preserves_higher_priority_train(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from types import SimpleNamespace

    from number_compiler.sequences.five_reverse import native_wake

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "1")
    monkeypatch.setattr(
        native_wake,
        "reflected_multiply_module",
        lambda: SimpleNamespace(five_wake_query=_native_wake_test_query),
    )
    seed = int(_source()[::-1])
    expected, origin = _literal(seed, 26)
    start = 700 - origin
    with FiveReverseTerm(seed, 26, max_state_bits=8000) as term:
        assert term.read_digit_band(start, 32) == expected[start : start + 32]
        counters = term.resource_ledger.counters
        assert counters["reflected_strip_wake_native_calls"] == 1
        assert counters["reflected_strip_contact_admissions"] == 1
        assert not counters.get("reflected_strip_wake_native_output_digits")
        assert not counters.get("reflected_strip_wake_admissions")


def test_native_wake_precheck_does_not_trust_an_interior_digit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from types import SimpleNamespace

    from number_compiler.sequences.five_reverse import native_wake

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "1")
    monkeypatch.setattr(
        native_wake,
        "reflected_multiply_module",
        lambda: SimpleNamespace(five_wake_query=_native_wake_test_query),
    )
    word = "512966670" + "3" * 25 + "111"
    seed = int((word[:20] + "4" + word[21:])[::-1])
    expected, _origin = _literal(seed, 24)
    with FiveReverseTerm(seed, 24, max_state_bits=4096) as term:
        assert term.read_digit_band(0, 25) == expected[:25]
        counters = term.resource_ledger.counters
        assert counters["reflected_strip_wake_native_precheck_digits"] == 1
        assert counters["reflected_strip_wake_native_calls"] == 1
        assert not counters.get("reflected_strip_wake_native_output_digits")
        assert not counters.get("reflected_strip_wake_admissions")


def test_native_wake_returns_the_checked_immutable_tuple(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from types import SimpleNamespace

    from number_compiler.sequences.five_reverse import native_wake
    from number_compiler.sequences.five_reverse.padded_train import FivePaddedWake

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "1")
    monkeypatch.setattr(
        native_wake,
        "reflected_multiply_module",
        lambda: SimpleNamespace(five_wake_query=_native_wake_test_query),
    )
    seed = int(("512966670" + "3" * 25 + "111")[::-1])
    with FiveReverseTerm(seed, 24, max_state_bits=4096) as term:
        actual = term.read_digit_band(0, 25)
        adapter = private_test_attribute(term, "_adapter")
        receipt = private_test_attribute(adapter, "_train")
        assert isinstance(receipt, FivePaddedWake)
        assert receipt.native_band is not None
        assert actual is receipt.native_band[1]


def test_native_wake_suppresses_output_for_ambiguous_high_suffix(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from types import SimpleNamespace

    from number_compiler.sequences.five_reverse import native_wake

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "1")
    monkeypatch.setattr(
        native_wake,
        "reflected_multiply_module",
        lambda: SimpleNamespace(five_wake_query=_native_wake_test_query),
    )
    seed = int(("512966670" + "3" * 25 + "11111")[::-1])
    expected, _origin = _literal(seed, 24)
    with FiveReverseTerm(seed, 24, max_state_bits=4096) as term:
        assert term.read_digit_band(0, 25) == expected[:25]
        counters = term.resource_ledger.counters
        assert counters["reflected_strip_wake_native_calls"] == 1
        assert counters["reflected_strip_wake_admissions"] == 1
        assert not counters.get("reflected_strip_wake_native_output_digits")
        assert not counters.get("reflected_strip_wake_native_band_hits")
