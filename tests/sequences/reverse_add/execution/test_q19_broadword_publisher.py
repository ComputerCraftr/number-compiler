"""Exact source tests for the width-growing Q19 pair-sum publisher."""

from collections.abc import Iterator
from itertools import product
from random import Random

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
    ReversePairOutputOccurrence,
)
from number_compiler.sequences.reverse_add.execution.q19_broadword_publisher import (
    PackedQ19,
    _prefix_carries,  # pyright: ignore[reportPrivateUsage]
    pack_q19_pair_lanes,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)
from tests.support.reference_arithmetic import (
    literal_reverse_add_digits,
    radix_digits_lsd,
)


@pytest.mark.parametrize("reverse", (False, True))
def test_prefix_carry_stops_when_propagation_is_absorbed(reverse: bool) -> None:
    class LiveMask(int):
        def __and__(self, other: int) -> int:
            assert self != 0, "absorbed propagation was processed again"
            return LiveMask(int(self) & other)

        def __lshift__(self, count: int) -> int:
            assert self != 0
            return LiveMask(int(self) << count)

        def __rshift__(self, count: int) -> int:
            assert self != 0
            return LiveMask(int(self) >> count)

    assert _prefix_carries(1, LiveMask(0), 100, reversed_order=reverse) == 1
    # The single propagating bit becomes empty after one doubling.
    result = _prefix_carries(1, LiveMask(1 << 6), 100, reversed_order=reverse)
    assert result == (1 if reverse else 65)


def test_pair_lane_packing_streams_once_across_byte_boundaries() -> None:
    def streamed(values: tuple[int, ...], seen: list[int]) -> Iterator[int]:
        for value in values:
            seen.append(value)
            yield value

    for count in range(20):
        values = tuple((7 * i + 3) % 19 for i in range(count))
        seen: list[int] = []
        actual = pack_q19_pair_lanes(streamed(values, seen))
        assert actual == sum(value << (6 * i) for i, value in enumerate(values))
        assert seen == list(values)


def test_packed_q19_successor_matches_independent_decimal_oracle() -> None:
    random = Random(7109)
    seeds: tuple[int, ...] = (
        0,
        1,
        9,
        10,
        19,
        99,
        196,
        100001,
        1000000001,
        10999,
        99999,
    )
    seeds += tuple(random.randrange(10**9) for _ in range(12))
    for seed in seeds:
        frame = PackedQ19.from_digits(radix_digits_lsd(seed, 10))
        for steps in range(1, 13):
            frame, emitted = frame.advance(emit_digits=True)
            expected = literal_reverse_add_digits(seed, steps)
            assert emitted == expected
            assert frame == PackedQ19.from_digits(expected)


def test_native_lower_carry_sweep_covers_every_three_pair_chain() -> None:
    from tests.support.reference_arithmetic import literal_pair_sum_successor

    for outer, middle, inner in product(range(1, 19), range(19), range(19)):
        packed = outer | (middle << 6) | (inner << 12)
        frame = PackedQ19(packed, 3, None)
        target, emitted = frame.advance(emit_digits=True)
        pair_field = (outer, middle, inner, inner, middle, outer)
        expected_pairs, _ = literal_pair_sum_successor(pair_field)
        expected_value = sum(pair * 10**index for index, pair in enumerate(pair_field))
        assert emitted is not None
        assert emitted == radix_digits_lsd(expected_value, 10)
        assert target == PackedQ19.from_digits(emitted)
        assert expected_pairs == tuple(
            digit + reflected
            for digit, reflected in zip(emitted, reversed(emitted), strict=True)
        )


def test_q19_palindrome_preimage_matches_literal_successor() -> None:
    for seed in range(10000):
        frame = PackedQ19.from_digits(radix_digits_lsd(seed, 10))
        target = seed + int(str(seed)[::-1])
        assert frame.next_is_palindrome() == (str(target) == str(target)[::-1])


def test_wide_growth_preimage_checks_each_pair_and_odd_center() -> None:
    count = 1024
    pairs = sum((11 if index % 3 else 0) << (6 * index) for index in range(count)) | 11
    assert PackedQ19(pairs, count, 0).next_is_palindrome()
    position = 713
    corrupted = (pairs & ~(63 << (6 * position))) | (10 << (6 * position))
    assert not PackedQ19(corrupted, count, 0).next_is_palindrome()
    assert not PackedQ19(pairs, count, 1).next_is_palindrome()


def test_joint_ordinary_xor_inverse_authenticates_one_reflected_source() -> None:
    from number_compiler.arithmetic.carry.joint_output_inverse import (
        recover_joint_operands,
    )

    for source in range(256):
        for reflected in range(256):
            ordinary = source + reflected
            xor = source + (source ^ reflected)
            assert recover_joint_operands(ordinary, xor) == (source, reflected)
    for source in (0, 10, 92, 98, 196, 216, 480):
        reflected = int(str(source)[::-1])
        frame = PackedQ19.from_joint_outputs(
            source + reflected, source + (source ^ reflected)
        )
        assert frame == PackedQ19.from_digits(radix_digits_lsd(source, 10))
    with pytest.raises(ValueError, match="decimal reflection"):
        PackedQ19.from_joint_outputs(12 + 34, 12 + (12 ^ 34))


def test_equal_reverse_add_output_does_not_bind_the_xor_source() -> None:
    from number_compiler.arithmetic.carry.joint_output_inverse import (
        recover_joint_operands,
    )

    ordinary = 13 + 31
    assert ordinary == 40 + 4 == 44
    first_xor = 13 + (13 ^ 31)
    second_xor = 40 + (40 ^ 4)
    assert (first_xor, second_xor) == (31, 84)
    assert recover_joint_operands(ordinary, first_xor) == (13, 31)
    assert recover_joint_operands(ordinary, second_xor) == (40, 4)
    # Both sources have the same Q19 event state. The ordered XOR output
    # still identifies different original operands.
    first = PackedQ19.from_joint_outputs(ordinary, first_xor)
    second = PackedQ19.from_joint_outputs(ordinary, second_xor)
    assert first == second == PackedQ19.from_digits((3, 1))
    assert first.next_is_palindrome()


def test_bounded_palindrome_search_reports_first_positive_arrival() -> None:
    from number_compiler.sequences.reverse_add.execution.power import (
        ReverseAddPoweredTerm,
    )

    term = ReverseAddPoweredTerm(196, 0)
    assert term.first_palindrome_within(0) is None
    assert term.first_palindrome_within(10) is None
    assert ReverseAddPoweredTerm(92, 0).first_palindrome_within(1) == 1
    assert ReverseAddPoweredTerm(98, 0).first_palindrome_within(1) is None


@pytest.mark.parametrize(
    ("seed", "inverse_squares"), ((1, 0), (196, 0), (4999405500, 1), (4999405510, 0))
)
def test_root_decimal_broadword_publisher_issues_exact_terminal_output(
    seed: int,
    inverse_squares: int,
) -> None:
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, radix_digits_lsd(seed, 10), base=10)
    try:
        occurrence = owner.publish_broadword_source(64)
        assert occurrence.temporal_steps == 64
        assert tuple(owner.iter_digits(occurrence)) == literal_reverse_add_digits(
            seed, 64
        )
        counters = ledger.counters
        assert (
            counters["reverse_q19_broadword_semantic_steps"] == 63 - 2 * inverse_squares
        )
        assert (
            counters.get("reverse_quotient_inverse_separator_squares", 0)
            == inverse_squares
        )
        assert counters["reverse_q19_broadword_endpoint_publications"] == 1
        assert counters.get("reverse_q19_primitive_pair_applications", 0) == 0
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


@pytest.mark.parametrize(("edited", "failure"), (("90", None), ("00", None), ("09", 9)))
def test_inverse_birth_reset_preserves_ordered_source_and_first_failed_edge(
    edited: str, failure: int | None
) -> None:
    from number_compiler.sequences.reverse_add.carry_boundary.q19_inverse_birth import (
        inverse_birth_reset_failure,
    )

    number = "90" * 2048 + "9"
    number = number[:8] + edited + number[10:]
    seed = int(number)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, radix_digits_lsd(seed, 10), base=10)
    try:
        source = owner.initial
        assert (
            inverse_birth_reset_failure(
                owner.arena, source.root, source.pair_width, ledger, owner.scratch_owner
            )
            == failure
        )
        output = owner.publish_broadword_source(64)
        assert tuple(owner.iter_digits(output)) == literal_reverse_add_digits(seed, 64)
        assert ledger.counters["reverse_q19_broadword_semantic_steps"] == (
            61 if failure is None else 63
        )
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


@pytest.mark.parametrize(("node_cap", "squares"), ((66_213, 0), (66_477, 1)))
def test_inverse_birth_charges_only_the_selected_source_grammar(
    node_cap: int, squares: int
) -> None:
    source = "90" * 2048 + "9"
    seed = int(source)
    ledger = ResourceLedger(max_nodes=node_cap)
    owner = ReversePairQ19OutputOwner(ledger, radix_digits_lsd(seed, 10), base=10)
    try:
        # Other issued grammar nodes are not descendants of this source.
        for count in range(2, 30):
            owner.arena.repeat(owner.arena.terminal(0), count)
        output = owner.publish_broadword_source(3)
        assert tuple(owner.iter_digits(output)) == literal_reverse_add_digits(seed, 3)
        assert (
            ledger.counters.get("reverse_quotient_inverse_separator_squares", 0)
            == squares
        )
        assert ledger.peak_nodes <= node_cap
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_dense_reset_language_keeps_the_packed_endpoint() -> None:
    random = Random(19)
    half = [18]
    while len(half) < 2049:
        if len(half) < 2048 and random.randrange(2):
            half.extend((9, half[-1]))
        else:
            half.append(18 - half[-1])
    high = [min(pair, 9) for pair in half[:-1]]
    low = [pair - digit for pair, digit in zip(half[:-1], high, strict=True)]
    digits = (*low, half[-1] // 2, *reversed(high))
    seed = int("".join(str(digit) for digit in reversed(digits)))
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    try:
        output = owner.publish_broadword_source(64)
        assert tuple(owner.iter_digits(output)) == literal_reverse_add_digits(seed, 64)
        assert (
            ledger.counters.get("reverse_quotient_inverse_separator_source_nodes", 0)
            == 0
        )
        assert ledger.counters["reverse_q19_broadword_semantic_steps"] == 63
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_broadword_owner_hit_precedes_source_pair_reconstruction(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    owner = ReversePairQ19OutputOwner(
        ResourceLedger(), radix_digits_lsd(196, 10), base=10
    )
    try:
        first = owner.publish_broadword_source(64)
        ledger = owner.ledger
        ledger.max_nodes = ledger.nodes
        ledger.max_cache_entries = ledger.entries
        before = (ledger.nodes, ledger.entries, ledger.peak_nodes, ledger.peak_entries)
        validate = owner.validate_issued_occurrence
        checks: list[ReversePairOutputOccurrence] = []

        def counted(occurrence: ReversePairOutputOccurrence) -> None:
            checks.append(occurrence)
            validate(occurrence)

        def forbidden(*_args: object, **_kwargs: object) -> object:
            raise AssertionError("warm Q19 lookup rebuilt its pair state")

        monkeypatch.setattr(PackedQ19, "from_digits", forbidden)
        monkeypatch.setattr(owner, "_full_summary", forbidden)
        monkeypatch.setattr(owner, "validate_issued_occurrence", counted)
        assert owner.publish_broadword_source(64) is first
        assert checks == [first]
        assert ledger.counters["reverse_q19_complete_action_hits"] == 1
        assert (
            ledger.nodes,
            ledger.entries,
            ledger.peak_nodes,
            ledger.peak_entries,
        ) == before
        ledger.max_nodes = ledger.nodes - 1
        with pytest.raises(BlockContextBudgetExceeded):
            owner.publish_broadword_source(64)
        ledger.max_nodes = ledger.nodes
        ledger.max_cache_entries = ledger.entries - 1
        with pytest.raises(BlockContextBudgetExceeded):
            owner.publish_broadword_source(64)
        ledger.max_cache_entries = ledger.entries
        with monkeypatch.context() as mutation:
            mutation.setattr(owner, "_digits", (6, 9, 2))
            with pytest.raises(ValueError, match="binding changed"):
                owner.publish_broadword_source(64)
        width = first.output_width
        try:
            object.__setattr__(first, "output_width", width + 1)
            with pytest.raises(ValueError, match="metadata was altered"):
                owner.publish_broadword_source(64)
        finally:
            object.__setattr__(first, "output_width", width)
    finally:
        owner.dispose()


def test_broadword_rejects_noncanonical_packed_sources() -> None:
    with pytest.raises(ValueError, match="canonical decimal digits"):
        PackedQ19.from_digits((1, True, 9))
    with pytest.raises(ValueError, match="leading zero"):
        PackedQ19.from_digits((1, 0))
    with pytest.raises(ValueError, match="packed Q19 pair extent"):
        PackedQ19(1 << 6, 1, None)
    with pytest.raises(ValueError, match="packed Q19 pair extent"):
        PackedQ19(-1, 1, None)
    with pytest.raises(ValueError, match="packed Q19 pair lane"):
        PackedQ19(19, 1, None)
    with pytest.raises(ValueError, match="packed Q19 pair lane"):
        PackedQ19(63, 1, None)
    with pytest.raises(ValueError, match="zero leading pair"):
        PackedQ19(0, 1, None)
    assert PackedQ19.from_digits(radix_digits_lsd(100001, 10)).count == 3
    assert PackedQ19.from_digits(radix_digits_lsd(1000000001, 10)).count == 5


def test_equal_pair_states_preserve_both_directional_carry_seams() -> None:
    first_digits = (1, 2, 7, 8)
    second_digits = (3, 4, 5, 6)
    first = PackedQ19.from_digits(first_digits)
    second = PackedQ19.from_digits(second_digits)
    assert first == second
    first_target, first_output = first.advance(emit_digits=True)
    second_target, second_output = second.advance(emit_digits=True)
    assert first_target == second_target
    assert first_output == second_output
    first_seed = sum(digit * 10**index for index, digit in enumerate(first_digits))
    second_seed = sum(digit * 10**index for index, digit in enumerate(second_digits))
    assert first_output == literal_reverse_add_digits(first_seed, 1)
    assert second_output == literal_reverse_add_digits(second_seed, 1)


def test_broadword_publication_failure_rolls_back_endpoint_and_suffix(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, radix_digits_lsd(196, 10), base=10)
    try:
        issued_before = dict(owner.audit_snapshot().issued.payload_view)
        nodes_before = len(owner.arena.nodes)
        entries_before, ledger_nodes_before = ledger.entries, ledger.nodes

        def fail_candidate(*_args: object, **_kwargs: object) -> object:
            raise RuntimeError("injected terminal certificate failure")

        monkeypatch.setattr(owner, "candidate", fail_candidate)
        with pytest.raises(RuntimeError, match="terminal certificate"):
            owner.publish_broadword_source(64)
        counters = ledger.counters
        assert counters["reverse_q19_broadword_semantic_steps"] == 63
        assert counters.get("reverse_q19_broadword_endpoint_publications", 0) == 0
        assert counters["reverse_q19_broadword_prefix_rounds"] > 0
        assert counters["reverse_q19_broadword_operand_bits"] > 0
        assert dict(owner.audit_snapshot().issued.payload_view) == issued_before
        assert len(owner.arena.nodes) == nodes_before
        assert (ledger.entries, ledger.nodes) == (
            entries_before,
            ledger_nodes_before,
        )
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_palindrome_outer_and_center_rejections_skip_lane_masks(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.reverse_add.execution import q19_broadword_publisher

    def fail(_count: int) -> tuple[int, int]:
        pytest.fail("rejected source constructed the full lane mask")

    frames = (PackedQ19(18, 1, None), PackedQ19(11, 1, 3), PackedQ19(8, 1, 5))
    monkeypatch.setattr(q19_broadword_publisher, "_lane_masks", fail)
    for frame in frames:
        assert not frame.next_is_palindrome()
