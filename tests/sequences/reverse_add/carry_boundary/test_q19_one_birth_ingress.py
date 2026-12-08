"""The initial one-birth carry is bound to the complete physical source."""

from __future__ import annotations

from random import Random

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
    ReversePairOutputOccurrence,
)
from number_compiler.sequences.reverse_add.carry_boundary import (
    q19_one_birth_ingress as ingress,
)
from number_compiler.sequences.reverse_add.carry_boundary.border_carry_safety import (
    BorderTile,
)
from number_compiler.sequences.reverse_add.carry_boundary.q19_one_birth_ingress import (
    first_birth_inner_carry,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)


def _literal_pair_sums(text: str) -> tuple[int, ...]:
    return tuple(
        int(left) + int(right) for left, right in zip(text, text[::-1], strict=True)
    )


def _physical_carry(digits: tuple[int, ...]) -> int:
    source = int("".join(map(str, reversed(digits))))
    born = source + int(str(source)[::-1])
    output = tuple(map(int, str(born)[::-1]))
    assert len(output) == len(digits) + 1
    carry = 0
    for i in range(len(output) - 2):
        carry = (output[i] + output[-1 - i] + carry) // 10
    return carry


def _outward_birth_digits(random: Random, width: int) -> tuple[int, ...]:
    interior = tuple(random.randrange(10) for _ in range(width - 2))
    return (8, *interior, 9)


def test_one_birth_singleton_matches_physical_inlet_and_budget() -> None:
    random = Random(20261127)
    hits = 0
    for width in range(8, 80):
        for _ in range(8):
            digits = _outward_birth_digits(random, width)
            inlet, visited = first_birth_inner_carry(digits, 8192)
            assert 0 <= visited <= width // 2 - 1
            if inlet is not None:
                hits += 1
                assert inlet == _physical_carry(digits)
                if visited > 3:
                    assert first_birth_inner_carry(digits, visited - 1)[0] is None
    assert hits > 500
    assert first_birth_inner_carry((8, 1, 2, 3, 4, 5, 6, 1), 20) == (None, 1)
    assert first_birth_inner_carry((8, 1, 2, 3, 4, 5, 6, 9), 2) == (None, 1)


def test_first_birth_inlet_covers_all_forcing_outer_sums() -> None:
    random = Random(20261128)
    for outer_sum in range(10, 19):
        hits = 0
        for width in range(8, 32):
            for _ in range(20):
                high = random.randint(max(1, outer_sum - 9), 9)
                digits = (
                    outer_sum - high,
                    *(random.randrange(10) for _ in range(width - 2)),
                    high,
                )
                inlet, _ = first_birth_inner_carry(digits, 100)
                if inlet is not None:
                    assert inlet == _physical_carry(digits)
                    hits += 1
        assert hits > 0


def test_live_birth_inlet_uses_a_non17_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    digits = tuple(map(int, "900544455995"[::-1]))
    results: list[tuple[tuple[int, ...], tuple[tuple[int, int] | None, ...]]] = []
    visits: list[int] = []
    for enabled in (False, True):
        with monkeypatch.context() as patch:
            if enabled:
                patch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
            else:
                patch.delenv(
                    "NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", raising=False
                )
            ledger = ResourceLedger()
            owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
            try:
                certificate = owner.certify_border_growth(
                    owner.initial, steps=4, window_digits=2
                )
                certificate.validate(owner, owner.initial)
                results.append((certificate.growth_word, certificate.outer_pairs))
                visits.append(
                    ledger.counters["reverse_q19_border_control_state_visits"]
                )
            finally:
                owner.dispose()
                assert ledger.entries == ledger.nodes == 0
    assert results[0] == results[1]
    assert results[0][0] == (1, 0, 1, 0)
    assert visits[1] < visits[0]


def test_live_border_uses_all_inlet_singleton_before_second_step(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    digits = tuple(map(int, "900544455998"[::-1]))  # 196 after 23 physical ticks
    results: list[tuple[tuple[int, ...], int, int, int]] = []
    original = first_birth_inner_carry

    def no_inlet(
        _owner: object,
        _source: object,
        _digits: object,
        _border: object,
        _horizon: int,
        _remaining: int,
        *,
        enabled: bool,
    ) -> tuple[None, int]:
        return None, 0

    for enable in (False, True):
        with monkeypatch.context() as patch:
            if not enable:
                patch.setattr(
                    ingress,
                    "bound_first_birth_inlet",
                    no_inlet,
                )
            ledger = ResourceLedger()
            owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
            try:
                cert = owner.certify_border_growth(
                    owner.initial, steps=8, window_digits=2
                )
                results.append(
                    (
                        cert.growth_word,
                        ledger.counters["reverse_q19_border_control_edge_transitions"],
                        ledger.counters.get(
                            "reverse_quotient_q19_birth_guard_contracted_rows", 0
                        ),
                        ledger.counters.get(
                            "reverse_quotient_q19_birth_guard_evaluated_rows", 0
                        ),
                    )
                )
            finally:
                owner.dispose()
            assert ledger.nodes == ledger.entries == 0
    assert original(digits, 8192)[0] in (0, 1)
    assert results[0][0] == results[1][0] == (1, 0, 1, 0, 1, 0, 1, 0)
    assert results[1][1] < results[0][1]
    assert results[1][2:] == (1, 3)


def _all_inlet_carries(pair_word: tuple[int, ...]) -> set[int]:
    result: set[int] = set()
    for inlet in (0, 1):
        low: list[int] = []
        high: list[int] = []
        carry = 0
        for pair in pair_word:
            low.append((pair + carry) % 10)
            carry = (pair + carry) // 10
        carry = inlet
        for pair in reversed(pair_word):
            high.append((pair + carry) % 10)
            carry = (pair + carry) // 10
        high.reverse()
        emitted = [low[i] + (1 if i == 0 else high[i - 1]) for i in range(len(low))]
        for inward in (0, 1):
            carry = inward
            for pair in reversed(emitted[2:]):
                carry = (pair + carry) // 10
            result.add(carry)
    return result


def test_singleton_matches_all_four_unconstrained_inlet_choices() -> None:
    random = Random(582311)
    for width in range(8, 60):
        for _ in range(16):
            digits = _outward_birth_digits(random, width)
            actual, _ = first_birth_inner_carry(digits, 8192)
            pairs = tuple(digits[i] + digits[-1 - i] for i in range(width // 2 - 1))
            if actual is not None:
                assert _all_inlet_carries(pairs) == {actual}


def test_equal_outer_pair_prefix_does_not_authorize_the_opposite_inlet() -> None:
    words = (
        (17, 9, 9, 9, 9, 6, 14, 3, 5, 0, 9, 7, 12, 6, 12, 17),
        (17, 9, 9, 9, 9, 14, 1, 5, 4, 3, 7, 0, 7, 18, 8, 1),
    )
    inlets: list[int | None] = []
    for pairs in words:
        low = [min(value, 9) for value in pairs]
        high = [value - digit for value, digit in zip(pairs, low, strict=True)]
        digits = tuple(low + list(reversed(high)))
        inlet, visited = first_birth_inner_carry(digits, 8192)
        assert visited > 5
        assert inlet == _physical_carry(digits)
        inlets.append(inlet)
    assert inlets == [1, 0]


def test_delayed_quiet_controls_do_not_create_future_authority() -> None:
    prefix = (
        17,
        6,
        0,
        2,
        2,
        2,
        2,
        2,
        2,
        11,
        2,
        2,
        2,
        4,
        2,
        14,
        11,
        2,
        8,
        2,
        2,
        2,
        13,
        14,
        2,
        2,
        12,
        2,
        0,
        14,
        6,
        2,
        16,
    )
    # Keep the initial collar fixed and alter the 45th folded column only.
    width_in_pairs = 220
    changed_column = 44
    original_first_deficit_return = 140
    changed_first_deficit_return = 131
    for changed, expected_return in (
        (False, original_first_deficit_return),
        (True, changed_first_deficit_return),
    ):
        pairs = list(prefix) + [2] * (width_in_pairs - len(prefix))
        if changed:
            pairs[changed_column] = 5
        low = [min(value, 9) for value in pairs]
        high = [value - digit for value, digit in zip(pairs, low, strict=True)]
        value = int("".join(map(str, low + high[::-1])))
        source = tuple(map(int, str(value)[::-1]))
        inlet, _ = first_birth_inner_carry(source, 8192)
        assert inlet == _physical_carry(source)
        first = None
        for tick in range(2 * expected_return):
            successor = value + int(str(value)[::-1])
            if tick % 2:
                outer_sum = int(str(successor)[0]) + successor % 10
                if outer_sum == 16:
                    assert int(str(value)[0]) + value % 10 == 8
                    first = (tick + 1) // 2
                    break
                assert outer_sum == 17
            value = successor
        assert first == expected_return


def test_seed196_five_column_failure_precedes_width_divergence() -> None:
    value = 196
    for _ in range(48):
        value += int(str(value)[::-1])
    source = str(value)
    assert tuple(int(source[i]) + int(source[~i]) for i in range(5)) == (
        17,
        4,
        10,
        9,
        4,
    )

    quiet_inlets: list[int] = []
    for _ in range(8):
        quiet_row = str(value + int(str(value)[::-1]))
        assert len(quiet_row) == len(str(value)) + 1
        carry = 0
        for low, high in zip(reversed(quiet_row[1:]), quiet_row[:-1], strict=True):
            carry = (int(low) + int(high) + carry) // 10
        quiet_inlets.append(carry)
        value = int(quiet_row) + int(quiet_row[::-1])
        assert len(str(value)) == len(quiet_row)
    assert quiet_inlets == [1] * 7 + [0]


def test_issued_noninitial_source_authenticates_the_born_inlet(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    ledger = ResourceLedger()
    digits = tuple(map(int, "130992928913"[::-1]))
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    try:
        source = owner.apply_pair_step(owner.initial)
        emitted = tuple(owner.digit(source, i) for i in range(source.output_width))
        assert "".join(map(str, reversed(emitted))) == "900544455998"
        carry, visits = ingress.bound_first_birth_inlet(
            owner, source, None, BorderTile(2, 90, 98), 2, 8192, enabled=True
        )
        assert visits > 0 and carry == _physical_carry(emitted)
        cert = owner.certify_border_growth(source, steps=5, window_digits=2)
        assert cert.growth_word == (0, 1, 0, 1, 0)
    finally:
        owner.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_source_transfer_cli_consumes_the_bounded_physical_guard(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    import json

    from number_compiler.api.cli import main

    original = ingress.bound_first_birth_inlet
    accepted: list[int] = []

    def counted(
        owner: ReversePairQ19OutputOwner,
        source: ReversePairOutputOccurrence,
        digits: tuple[int, ...] | None,
        border: BorderTile,
        horizon: int,
        remaining: int,
        *,
        enabled: bool,
    ) -> tuple[int | None, int]:
        result = original(
            owner, source, digits, border, horizon, remaining, enabled=enabled
        )
        if result[0] is not None:
            accepted.append(result[0])
        return result

    args = [
        "reverse-add",
        "--seed",
        "82000123499",
        "--nth",
        "1",
        "--no-value",
        "--info",
        "temporal.matrix",
        "--temporal-matrix-kind",
        "source-transfer",
        "--temporal-matrix-steps",
        "2",
        "--temporal-matrix-pair-depth",
        "2",
        "--format",
        "json",
    ]
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", raising=False)
    assert main(args) == 2
    assert "no certified K-digit carry phase" in capsys.readouterr().err
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    monkeypatch.setattr(ingress, "bound_first_birth_inlet", counted)
    assert main(args) == 0
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.matrix"]
    assert accepted and packet["status"] == "available"
    value = 82000123499
    source = value + int(str(value)[::-1])
    digits = str(source)
    assert packet["source_pair"] == [int(digits[-3]), int(digits[2])]
    growth: list[int] = []
    for _ in range(2):
        successor = source + int(str(source)[::-1])
        growth.append(int(len(str(successor)) > len(str(source))))
        source = successor
    assert packet["source_width_growth"] == growth
    endpoint = str(source)
    assert [int(endpoint[-3]), int(endpoint[2])] in packet["conditional_endpoint_pairs"]


def test_seed196_bounded_growth_refuses_when_later_boundary_is_ambiguous(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.reverse_add.admission.q19_border_control import (
        BoundaryControlNotAuthorized,
    )

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    ledger = ResourceLedger()
    digits = tuple(map(int, "900544455998"[::-1]))
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    try:
        certificate = owner.certify_border_growth(
            owner.initial, steps=10, window_digits=2
        )
        assert certificate.growth_word == (1, 0, 1, 0, 1, 0, 1, 0, 0, 1)
        assert certificate.final_width == 17
        with pytest.raises(BoundaryControlNotAuthorized, match="alternatives disagree"):
            owner.certify_border_growth(owner.initial, steps=16, window_digits=2)
    finally:
        owner.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_equal_initial_border_and_inlet_do_not_authorize_the_next_return() -> None:
    first = (947964476698, 941849960998)
    initial_inlets: list[int] = []
    next_inlets: list[int] = []
    for value in first:
        digits = tuple(map(int, str(value)[::-1]))
        assert str(value)[:2] == "94" and str(value)[-2:] == "98"
        inlet, _ = first_birth_inner_carry(digits, 100)
        assert inlet == _physical_carry(digits)
        assert inlet is not None
        initial_inlets.append(inlet)
        growth: list[int] = []
        for _ in range(2):
            successor = value + int(str(value)[::-1])
            growth.append(len(str(successor)) - len(str(value)))
            value = successor
        assert growth == [1, 0]
        returned = tuple(map(int, str(value)[::-1]))
        next_inlet, _ = first_birth_inner_carry(returned, 100)
        assert next_inlet == _physical_carry(returned)
        assert next_inlet is not None
        next_inlets.append(next_inlet)
    assert initial_inlets == [0, 0]
    assert next_inlets == [1, 0]


def test_equal_outer_aperture_and_growth_do_not_authorize_final_quiet_inlet(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", raising=False)
    sources = (
        "971405376441322318710073900000000000000008",
        "971405376441322318710273900000000000000008",
    )
    assert len(sources[0]) == len(sources[1]) == 42
    assert sources[0][:20] == sources[1][:20]
    assert sources[0][-20:] == sources[1][-20:]
    final_pairs: list[tuple[int, int]] = []
    for source in sources:
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(
            ledger, tuple(map(int, source[::-1])), base=10
        )
        try:
            certificate = owner.certify_border_growth(
                owner.initial, steps=4, window_digits=2
            )
            certificate.validate(owner, owner.initial)
            assert certificate.growth_word == (1, 0, 1, 0)
            assert certificate.outer_pairs[-1] is None
            value = int(source)
            for growth in certificate.growth_word:
                result = value + int(str(value)[::-1])
                assert len(str(result)) - len(str(value)) == growth
                value = result
            final_pairs.append((int(str(value)[0]), value % 10))
        finally:
            owner.dispose()
            assert ledger.nodes == ledger.entries == 0
    assert final_pairs == [(9, 8), (8, 8)]


def test_birth_quiet_birth_keeps_the_ordered_physical_core() -> None:
    from number_compiler.sequences.reverse_add.execution.q19_broadword_publisher import (
        PackedQ19,
    )
    from number_compiler.sequences.reverse_add.execution.q19_event_spans import (
        earliest_palindrome,
    )

    sources = ("903300000000000005", "903300300000000005")
    expected = ((9, 9, 6, 0, 0, 0), (9, 9, 6, 6, 12, 6))
    cores = ((0, 3, 3, 0, 0, 0, 0, 0), (0, 3, 3, 0, 0, 3, 0, 0))
    for source, core, target in zip(sources, cores, expected, strict=True):
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(
            ledger, tuple(map(int, reversed(source))), base=10
        )
        try:
            certificate = owner.certify_border_growth(
                owner.initial, steps=3, window_digits=2
            )
            certificate.validate(owner, owner.initial)
            assert certificate.growth_word == (1, 0, 1)
            assert certificate.outer_pairs == ((9, 5), (1, 4), (5, 5), (1, 0))
        finally:
            owner.dispose()
        assert ledger.nodes == ledger.entries == 0
        value = int(source)
        frame = PackedQ19.from_digits(tuple(map(int, reversed(source))))
        assert tuple((frame.pairs >> (6 * i)) & 63 for i in range(1, 9)) == core
        assert earliest_palindrome(frame, 3, shared_cache=False) == 2
        growth: list[int] = []
        for _ in range(3):
            successor = value + int(str(value)[::-1])
            growth.append(len(str(successor)) - len(str(value)))
            frame, _ = frame.advance()
            assert frame == PackedQ19.from_digits(
                tuple(map(int, reversed(str(successor))))
            )
            value = successor
        assert growth == [1, 0, 1]
        assert tuple((frame.pairs >> (6 * i)) & 63 for i in range(3, 9)) == target


@pytest.mark.parametrize(
    ("source", "steps", "emitted", "reads", "work", "tile"),
    (
        (
            "971405376441322310000000000000000000000008",
            4,
            "971405376441322310000000000000000000000008",
            42,
            150,
            BorderTile(2, 90, 98),
        ),
        ("742428765391", 5, "935996589638", 12, 30, BorderTile(2, 97, 68)),
    ),
)
def test_four_step_quiet_aperture_is_source_bound_and_transactional(
    monkeypatch: pytest.MonkeyPatch,
    source: str,
    steps: int,
    emitted: str,
    reads: int,
    work: int,
    tile: BorderTile,
) -> None:
    from number_compiler.sequences.reverse_add.carry_boundary import (
        q19_final_quiet_aperture as quiet,
    )

    value = int(emitted)
    calls = 0

    def exact_step(
        high: bytes, low: bytes, width: int, steps: int, multiplier: int, cap: int
    ) -> tuple[bytes, bytes, int, int]:
        nonlocal value, calls
        current = str(value)
        assert high == bytes(map(int, current[: len(high)]))
        assert low == bytes(map(int, current[-1 : -len(low) - 1 : -1]))
        assert width == len(current) and steps == multiplier == 1 and cap == width + 1
        value += int(current[::-1])
        following = str(value)
        depth = len(high) - 1
        calls += 1
        return (
            bytes(map(int, following[:depth])),
            bytes(map(int, following[-1 : -depth - 1 : -1])),
            len(following),
            2 * depth + len(following) - width,
        )

    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", raising=False)
    monkeypatch.setattr(quiet, "decimal_edge_platform_supported", lambda: True)
    monkeypatch.setattr(quiet, "decimal_edge_kernel", lambda: exact_step)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, tuple(map(int, source[::-1])), base=10)
    try:
        weak = owner.certify_border_growth(owner.initial, steps=steps, window_digits=2)
        assert weak.outer_pairs[-1] is None
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", "1")
        certificate = owner.certify_border_growth(
            owner.initial, steps=steps, window_digits=2
        )
        certificate.validate(owner, owner.initial)
        assert certificate.growth_word[-4:] == (1, 0, 1, 0)
        assert certificate.outer_pairs[-1] == (9, 8)
        assert certificate.window_tiles[-1] == tile
        assert calls == 4
        assert ledger.counters["reverse_quotient_q19_edge_source_reads"] == reads
        assert ledger.counters["reverse_quotient_q19_edge_cells"] == work
        assert certificate.aperture_budget > 0
        ring = certificate.temporal_ring_bank(duration=2, positions=(0,))
        comparison = certificate.directed_growth_diagonal(0, 0, window=2)
        ring.validate()
        comparison.validate_source_authority()
        assert ledger.audit_payload_contracts().owns_root(
            "reverse_add", owner, ledger=ledger
        )
        monkeypatch.delenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT")
        assert (
            owner.certify_border_growth(owner.initial, steps=steps, window_digits=2)
            is weak
        )
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", "1")
        assert (
            owner.certify_border_growth(owner.initial, steps=steps, window_digits=2)
            is certificate
        )
        with pytest.raises(ValueError, match="retained certificate exceeds"):
            owner.certify_border_growth(
                owner.initial,
                steps=steps,
                window_digits=2,
                max_states=certificate.aperture_budget - 1,
            )
        saved_budget = certificate.aperture_budget
        object.__setattr__(certificate, "aperture_budget", 0)
        with pytest.raises(ValueError, match="certificate was altered"):
            owner.certify_border_growth(owner.initial, steps=steps, window_digits=2)
        object.__setattr__(certificate, "aperture_budget", saved_budget)
        original = owner.initial_digits
        monkeypatch.setattr(owner, "_digits", (original[0] ^ 1, *original[1:]))
        with pytest.raises(ValueError, match="binding changed"):
            owner.certify_border_growth(owner.initial, steps=steps, window_digits=2)
        monkeypatch.setattr(owner, "_digits", original)
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_quiet_aperture_refusal_and_budget_publish_nothing(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.reverse_add.carry_boundary import (
        q19_final_quiet_aperture as quiet,
    )

    source = "971405376441322310000000000000000000000008"
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, tuple(map(int, source[::-1])), base=10)
    monkeypatch.setattr(quiet, "decimal_edge_platform_supported", lambda: True)
    calls = 0

    def refuse(
        _high: bytes, _low: bytes, _width: int, _steps: int, _m: int, _cap: int
    ) -> tuple[None, None, int, int]:
        nonlocal calls
        calls += 1
        return None, None, 0, 5

    monkeypatch.setattr(quiet, "decimal_edge_kernel", lambda: refuse)
    outer: list[tuple[int, int] | None] = [None] * 5
    tiles: list[BorderTile | None] = [None] * 5
    try:
        assert quiet.fill_final_quiet(
            owner, owner.initial, [1, 0, 1, 0], 213, (outer, tiles)
        ) == (0, 0)
        assert calls == 0
        assert quiet.fill_final_quiet(
            owner, owner.initial, [1, 0, 1, 0], 214, (outer, tiles)
        ) == (21, 0)
        assert calls == 1
        assert outer == [None] * 5 and tiles == [None] * 5
        assert ledger.counters["reverse_quotient_q19_edge_cells"] == 5

        def wrong_width(
            high: bytes, low: bytes, width: int, _steps: int, _m: int, _cap: int
        ) -> tuple[bytes, bytes, int, int]:
            return high, low, width, 1

        monkeypatch.setattr(quiet, "decimal_edge_kernel", lambda: wrong_width)
        with pytest.raises(ValueError, match="disagrees with certified width"):
            quiet.fill_final_quiet(
                owner, owner.initial, [1, 0, 1, 0], 214, (outer, tiles)
            )
        assert outer == [None] * 5 and tiles == [None] * 5
        other_ledger = ResourceLedger()
        other = ReversePairQ19OutputOwner(other_ledger, (1,) * 42, base=10)
        try:
            with pytest.raises(ValueError, match="another request"):
                quiet.fill_final_quiet(
                    owner, other.initial, [1, 0, 1, 0], 214, (outer, tiles)
                )
        finally:
            other.dispose()
            assert other_ledger.entries == other_ledger.nodes == 0
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_issued_quiet_window_forces_the_next_birth_inlet() -> None:
    value = 9111111111111118
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(
        ledger, tuple(map(int, str(value)[::-1])), base=10
    )
    try:
        source = owner.initial
        certificate = owner.certify_border_growth(source, steps=2, window_digits=6)
        certificate.validate(owner, source)
        assert certificate.growth_word == (1, 0)
        assert certificate.window_tiles[1] == BorderTile(6, 172222, 222237)
        assert certificate.outer_pairs[2] == (9, 8)
        value += int(str(value)[::-1])
        first = str(value)
        pairs = _literal_pair_sums(first)
        assert pairs[:6] == (8, 10, 4, 4, 4, 4)
        value += int(first[::-1])
        returned = tuple(map(int, str(value)[::-1]))
        inlet, _ = first_birth_inner_carry(returned, 100)
        assert inlet == _physical_carry(returned) == 1
    finally:
        owner.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_equal_issued_half_summaries_do_not_authorize_successor_inlet(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    summaries: list[tuple[int, int, int]] = []
    inlets: list[tuple[int | None, int | None]] = []
    for value in (975386301448, 972893119448):
        assert str(value)[:2] == "97" and str(value)[-2:] == "48"
        ledger = ResourceLedger()
        digits = tuple(map(int, str(value)[::-1]))
        owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
        try:
            source = owner.initial
            owner.validate(source)
            half = owner.range_summary(source.root, 0, 6)
            summaries.append((half.length, half.domain, half.f9))
            first = owner.certify_border_growth(source, steps=2, window_digits=2)
            assert first.growth_word == (1, 0)
            assert first.birth_inlet == _physical_carry(digits) == 0
            first.validate(owner, source)
            for _ in range(2):
                value += int(str(value)[::-1])
        finally:
            owner.dispose()
        assert ledger.nodes == ledger.entries == 0

        returned = tuple(map(int, str(value)[::-1]))
        next_ledger = ResourceLedger()
        next_owner = ReversePairQ19OutputOwner(next_ledger, returned, base=10)
        try:
            next_source = next_owner.initial
            successor = next_owner.certify_border_growth(
                next_source, steps=2, window_digits=2
            )
            successor.validate(next_owner, next_source)
            assert successor.birth_inlet == _physical_carry(returned)
            inlets.append((first.birth_inlet, successor.birth_inlet))
        finally:
            next_owner.dispose()
        assert next_ledger.nodes == next_ledger.entries == 0
    assert summaries == [(6, -1, 1), (6, -1, 1)]
    assert inlets == [(0, 0), (0, 1)]


def test_seed196_first_bad_is_a_physical_inward_carry_not_a_width_change() -> None:
    value = 196
    for _ in range(48):
        value += int(str(value)[::-1])
    assert value == 92502871604050616929528
    carries: list[int] = []
    for _ in range(8):
        born = value + int(str(value)[::-1])
        digits = str(born)
        pairs = (
            int(a) + int(b) for a, b in zip(digits[1:], digits[-2::-1], strict=True)
        )
        carry = next((int(pair > 9) for pair in pairs if pair != 9), 0)
        carries.append(carry)
        successor = born + int(str(born)[::-1])
        if len(carries) == 8:
            assert len(str(born)) == len(str(value)) + 1
            assert len(str(successor)) == len(str(born))
        value = successor
    assert carries == [1] * 7 + [0]


@pytest.mark.parametrize("guarded_first", (False, True))
def test_birth_receipt_scope_survives_flag_changes_and_rejects_tampering(
    monkeypatch: pytest.MonkeyPatch, guarded_first: bool
) -> None:
    flag = "NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS"
    digits = tuple(map(int, "900544455998"[::-1]))
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    try:
        if guarded_first:
            monkeypatch.setenv(flag, "1")
        else:
            monkeypatch.delenv(flag, raising=False)
        first = owner.certify_border_growth(owner.initial, steps=8, window_digits=2)
        if guarded_first:
            assert first.birth_inlet == 0
            monkeypatch.delenv(flag, raising=False)
        else:
            assert first.birth_inlet is None
            monkeypatch.setenv(flag, "1")
        second = owner.certify_border_growth(owner.initial, steps=8, window_digits=2)
        if guarded_first:
            assert second is not first and second.birth_inlet is None
            monkeypatch.setenv(flag, "1")
            assert (
                owner.certify_border_growth(owner.initial, steps=8, window_digits=2)
                is first
            )
        else:
            assert second is first
        first.validate(owner, owner.initial)
        second.validate(owner, owner.initial)
        audit = collect_ledger_metrics(ledger)
        assert audit.resource_audit_complete == 1
        assert audit.forbidden_future_payloads == 0
        before = first.birth_inlet
        object.__setattr__(first, "birth_inlet", 1)
        with pytest.raises(ValueError, match="changed|altered|retained"):
            first.validate(owner, owner.initial)
        object.__setattr__(first, "birth_inlet", before)
        first.validate(owner, owner.initial)
    finally:
        owner.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("failure", (RuntimeError, KeyboardInterrupt))
def test_border_metric_failure_rolls_back_only_new_receipt(
    monkeypatch: pytest.MonkeyPatch, failure: type[BaseException]
) -> None:
    from number_compiler.resources.metric_keys import reverse_add as keys

    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(
        ledger, tuple(map(int, "900544455998"[::-1])), base=10
    )
    try:
        source = owner.initial
        retained = owner.certify_border_growth(source, steps=2, window_digits=2)
        memo = owner.issuance_registry.border_certificates
        original_usage = ledger.account_usage(memo.owner)
        original_bump = ledger.bump

        def fail_certificate(counter: str, amount: int = 1) -> None:
            if counter == keys.REVERSE_Q19_BORDER_CONTROL_CERTIFICATES:
                raise failure("injected certificate metric failure")
            original_bump(counter, amount)

        with monkeypatch.context() as patch:
            patch.setattr(ledger, "bump", fail_certificate)
            with pytest.raises(failure, match="injected certificate metric failure"):
                owner.certify_border_growth(source, steps=3, window_digits=2)
        assert ledger.account_usage(memo.owner) == original_usage
        assert owner.issuance_registry.lookup_border(source, 2, 2) is retained
        assert owner.issuance_registry.lookup_border(source, 3, 2) is None

        def hidden_lookup(*_args: object, **_kwargs: object) -> None:
            return None

        with monkeypatch.context() as patch:
            patch.setattr(owner.issuance_registry, "lookup_border", hidden_lookup)
            patch.setattr(ledger, "bump", fail_certificate)
            with pytest.raises(failure, match="injected certificate metric failure"):
                owner.certify_border_growth(source, steps=2, window_digits=2)
        assert ledger.account_usage(memo.owner) == original_usage
        assert owner.issuance_registry.lookup_border(source, 2, 2) is retained
        retained.validate(owner, source)
        retry = owner.certify_border_growth(source, steps=3, window_digits=2)
        retry.validate(owner, source)
    finally:
        owner.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_pointed_equal_first_observation_does_not_merge_ordered_successors() -> None:
    """The original and newborn inward ports must remain separate."""
    observations: list[tuple[tuple[int, int], tuple[int, int, int]]] = []
    for value in (8390199009, 8390190009):
        source = str(value)
        source_pairs = _literal_pair_sums(source)
        assert source_pairs[:3] == (17, 3, 9)
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(
            ledger, tuple(map(int, source[::-1])), base=10
        )
        try:
            certificate = owner.certify_border_growth(
                owner.initial, steps=2, window_digits=3
            )
            certificate.validate(owner, owner.initial)
            assert certificate.growth_word == (1, 0)
        finally:
            owner.dispose()
        assert ledger.nodes == ledger.entries == 0
        born = value + int(source[::-1])
        born_text = str(born)
        born_pairs = _literal_pair_sums(born_text)

        def reset(pairs: tuple[int, ...]) -> int:
            return next((int(pair > 9) for pair in pairs if pair != 9), 0)

        inlets = (reset(source_pairs[3:]), reset(born_pairs[3:]))
        successor = born + int(born_text[::-1])
        successor_text = str(successor)
        successor_pairs = _literal_pair_sums(successor_text)
        observations.append(
            (inlets, (successor_pairs[0], successor_pairs[1], successor_pairs[2]))
        )
    assert observations == [((1, 0), (17, 3, 7)), ((0, 0), (17, 3, 5))]


@pytest.mark.parametrize(
    ("value", "first_failed_return"), ((8390199009, 5), (8390190009, 4))
)
def test_pointed_pair_sources_have_distinct_first_failed_return(
    value: int, first_failed_return: int
) -> None:
    """Count birth/quiet returns, rather than physical ticks or aperture depth."""
    for return_index in range(1, first_failed_return + 1):
        source = str(value)
        assert int(source[0]) + int(source[-1]) == 17
        born = value + int(source[::-1])
        born_text = str(born)
        assert len(born_text) == len(source) + 1
        pairs = _literal_pair_sums(born_text)
        assert pairs[0] == 8
        inward = next((int(pair > 9) for pair in pairs[2:] if pair != 9), 0)
        successor = born + int(born_text[::-1])
        assert len(str(successor)) == len(born_text)
        succeeds = pairs[1] + inward >= 10
        next_outer = int(str(successor)[0]) + successor % 10
        assert next_outer == (17 if succeeds else 16)
        assert succeeds == (return_index < first_failed_return)
        value = successor
