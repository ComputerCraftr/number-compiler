"""Independent physical oracles for guarded source-generated GT/EQ/LT powers."""

from __future__ import annotations

import json
from dataclasses import fields

import pytest

from number_compiler.api import cli, cli_render
from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.fields.decimal_pair_partition import DecimalPairBand
from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.resources.metric_keys.double_reverse import (
    DOUBLE_REVERSE_PERIODIC_BANK_MOORE_CONSTRUCTIONS,
    DOUBLE_REVERSE_PERIODIC_BANK_MOORE_OUTPUT_EVALUATIONS,
    DOUBLE_REVERSE_PERIODIC_BANK_TEMPORAL_STATES,
)
from number_compiler.sequences.double_reverse import (
    protected_temporal_bank as protected_temporal_bank_module,
)
from number_compiler.sequences.double_reverse._temporal_bank_authority import (
    SourceRecordAuthority,
)
from number_compiler.sequences.double_reverse._temporal_bank_authority import (
    validate_source_record as validate_source_record_owner,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.protected_temporal_bank import (
    BANK_CHANNELS,
    PeriodicBankFrame,
    ProtectedPeriodicBank,
    RelativePairAction,
    TemporalBankChannel,
    bank_channel_name,
    certified_periodic_region,
    parse_bank_channel,
    protected_periodic_bank,
)
from number_compiler.sequences.double_reverse.temporal_hashlife import growth_ports
from number_compiler.sequences.double_reverse.temporal_hashlife_types import (
    UncertifiedPointedStencilError,
)


def literal_t(x: int) -> int:
    return 2 * int(str(x)[::-1])


def _assert_physical_bank(
    bank: ProtectedPeriodicBank, source: str, phase: int, cut: int, ticks: int
) -> None:
    totals = {bank_channel_name(channel): 0 for channel in BANK_CHANNELS}
    x = int(source)
    for pair_time in range(ticks // 2):
        left, right = growth_ports(phase, pair_time)
        word = str(x)
        before = (int(word[cut + left]), int(word[len(source) - 1 - cut + right]))
        x = literal_t(literal_t(x))
        nl, nr = growth_ports(phase, pair_time + 1)
        word = str(x)
        after = (int(word[cut + nl]), int(word[len(source) - 1 - cut + nr]))
        frame = bank.at(pair_time)
        assert frame.digits == before and frame.next_digits == after
        assert (frame.growth_left, frame.growth_right) == (nl - left, nr - right)
        assert frame.borrow_left == (
            int(after[0] < before[0]),
            int(after[0] <= before[0]),
        )
        assert frame.borrow_right == (
            int(after[1] < before[1]),
            int(after[1] <= before[1]),
        )
        for channel in BANK_CHANNELS:
            totals[bank_channel_name(channel)] += frame.scalar(channel)
    assert bank.counts() == totals


def test_bank_channel_wire_spellings_parse_to_owner_identities() -> None:
    assert parse_bank_channel("gt_high") is DecimalPairBand.GT_HIGH
    assert parse_bank_channel("carry_xor") is TemporalBankChannel.CARRY_XOR
    assert tuple(bank_channel_name(channel) for channel in BANK_CHANNELS) == (
        "lt_low",
        "lt_high",
        "eq",
        "gt_low",
        "gt_high",
        "f5",
        "carry_left",
        "carry_right",
        "carry_xor",
        "borrow_left_0",
        "borrow_left_1",
        "borrow_right_0",
        "borrow_right_1",
        "growth_left",
        "growth_right",
    )


@pytest.mark.parametrize(
    "upper,lower,phase",
    [("17", "88", 0), ("17", "42", 1), ("48", "42", 2), ("48", "88", 3)],
)
@pytest.mark.parametrize(
    "word,period", [("48", 2), ("59", 2), ("90", 2), ("01", 2), ("123", 3), ("3", 1)]
)
def test_periodic_bank_matches_literally_evolved_symmetric_rays(
    upper: str,
    lower: str,
    phase: int,
    word: str,
    period: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    middle = word * (60 // len(word))
    seed = int(upper + middle + lower)
    # Nine F-steps make the phase-dependent births asymmetric for phases 0
    # and 2, so swapping L and R in the right coordinate cannot pass.
    f_steps, coordinate = 9, 20
    source_width = len(str(seed))
    with DoubleReverseTerm(seed, 2 * f_steps) as term:
        engine = term.temporal_engine
        assert engine.certify(term.source_root) == phase
        bank = term.protected_temporal_bank(coordinate, period=period)
        assert bank.represented_steps == f_steps
        assert bank.physical_prefix == 0
        original_validate = validate_source_record_owner
        validations = 0

        def counted_validate(record: object) -> SourceRecordAuthority:
            nonlocal validations
            validations += 1
            return original_validate(record)

        monkeypatch.setattr(
            protected_temporal_bank_module,
            "validate_source_record",
            counted_validate,
        )
        selected_frames, authority = bank.authorized_frames(2, 3)
        monkeypatch.setattr(
            protected_temporal_bank_module,
            "validate_source_record",
            original_validate,
        )
        assert validations == 1
        assert selected_frames == tuple(bank.at(tick) for tick in range(2, 5))
        assert authority.record is bank
        assert set(bank.counts()) == {
            bank_channel_name(channel) for channel in BANK_CHANNELS
        }
        value = seed
        expected_counts = {bank_channel_name(channel): 0 for channel in BANK_CHANNELS}
        for tick in range(f_steps):
            frame = bank.at(tick)
            source = str(value)
            left, right = growth_ports(phase, tick)
            assert len(source) == source_width + left + right
            left_position = coordinate + left
            right_position = source_width - 1 - coordinate + right
            actual = (
                int(source[left_position]),
                int(source[right_position]),
            )
            # Both positions reflect across the actual changing width:
            # left=i+L, right=w-1-i+R, and L+R is total growth.
            assert left_position + right_position == len(source) - 1
            assert frame.digits == actual
            pair = sum(actual)
            assert frame.pair == pair
            assert (
                frame.lt_low,
                frame.lt_high,
                frame.eq,
                frame.gt_low,
                frame.gt_high,
            ) == (
                int(pair < 5),
                int(5 <= pair <= 8),
                int(pair == 9),
                int(10 <= pair <= 14),
                int(15 <= pair <= 18),
            )
            assert frame.carry_xor == ((actual[0] >= 5) ^ (actual[1] >= 5))
            for channel in BANK_CHANNELS:
                expected_counts[bank_channel_name(channel)] += frame.scalar(channel)
            value = literal_t(literal_t(value))
            next_s = str(value)
            next_left, next_right = growth_ports(phase, tick + 1)
            assert len(next_s) == source_width + next_left + next_right
            next_pair = (
                int(next_s[coordinate + next_left]),
                int(next_s[source_width - 1 - coordinate + next_right]),
            )
            assert frame.next_digits == next_pair
            assert frame.borrow_left == (
                int(next_pair[0] < actual[0]),
                int(next_pair[0] < actual[0] + 1),
            )
            assert frame.borrow_right == (
                int(next_pair[1] < actual[1]),
                int(next_pair[1] < actual[1] + 1),
            )
            next_birth_left, next_birth_right = growth_ports((phase + 2 * tick) % 4, 1)
            assert (frame.growth_left, frame.growth_right) == (
                next_birth_left,
                next_birth_right,
            )
            assert frame.growth == next_birth_left + next_birth_right
        assert bank.counts() == expected_counts
        assert term.published_image is None
        assert collect_ledger_metrics(term.resource_ledger).resource_audit_complete == 1


def test_periodicity_guard_uses_exact_slp_repeat_without_expansion() -> None:
    arena = SLPArena()
    huge = arena.repeat(arena.word([4, 8]), 10**12)
    assert certified_periodic_region(arena, huge, 10**6, 10**12, 0, (4, 8))
    assert not certified_periodic_region(arena, huge, 10**6, 10**12, 0, (8, 4))
    assert certified_periodic_region(arena, huge, 10**6 + 1, 10**12, 1, (8, 4))


def test_guard_rejects_one_wrong_interior_digit_and_missing_halo() -> None:
    text = "17" + "48" * 30 + "88"
    seed = int(text)
    with DoubleReverseTerm(seed, 20) as term:
        assert term.protected_temporal_bank(20, period=2).f_steps == 10
        with pytest.raises(UncertifiedPointedStencilError, match="halo"):
            term.protected_temporal_bank(0, period=2)
        with pytest.raises(UncertifiedPointedStencilError, match="periodic"):
            term.protected_temporal_bank(20, period=1)
    mutated = text[:27] + ("9" if text[27] != "9" else "5") + text[28:]
    with (
        DoubleReverseTerm(int(mutated), 20) as term,
        pytest.raises(UncertifiedPointedStencilError, match="periodic"),
    ):
        term.protected_temporal_bank(20, period=2)


def test_temporal_moore_does_not_conflate_different_gt_high_outputs() -> None:
    # Alternating paired rays have GT-high innovations even while a shared
    # two-cell border remains in the same unconditional 4-phase cylinder.
    seed = int("17" + "48" * 30 + "88")
    with DoubleReverseTerm(seed, 20) as term:
        bank = term.protected_temporal_bank(20, period=2)
        values = [bank.at(tick).gt_high for tick in range(10)]
        assert 0 in values and 1 in values
        assert bank.moore_classes is not None
        assert bank.moore_classes["gt_high"] > 1
        assert bank.moore_classes["eq"] == 1
        metrics = term.metrics()
        temporal_states = metrics[DOUBLE_REVERSE_PERIODIC_BANK_TEMPORAL_STATES]
        assert metrics[DOUBLE_REVERSE_PERIODIC_BANK_MOORE_CONSTRUCTIONS] == 16
        # Fifteen scalar projections plus the joint scalar-output projection.
        assert (
            metrics[DOUBLE_REVERSE_PERIODIC_BANK_MOORE_OUTPUT_EVALUATIONS]
            == 30 * temporal_states
        )


def test_protected_bank_readers_require_live_unchanged_source_authority() -> None:
    seed = int("17" + "48" * 30 + "88")

    def read_at(record: ProtectedPeriodicBank) -> object:
        return record.at(0)

    def read_counts(record: ProtectedPeriodicBank) -> object:
        return record.counts()

    def read_extent(record: ProtectedPeriodicBank) -> object:
        return record.represented_steps

    readers = (read_at, read_counts, read_extent)
    with DoubleReverseTerm(seed, 20) as term:
        bank = term.protected_temporal_bank(20, period=2)
        forged = type(bank)(
            **{field.name: getattr(bank, field.name) for field in fields(type(bank))}
        )
        for read in readers:
            with pytest.raises(ValueError, match="source authority"):
                read(forged)

        original_steps = bank.f_steps
        object.__setattr__(bank, "f_steps", original_steps + 1)
        for read in readers:
            with pytest.raises(ValueError, match="source authority"):
                read(bank)
        object.__setattr__(bank, "f_steps", original_steps)
        assert bank.represented_steps == original_steps

    with pytest.raises(ValueError, match="source authority"):
        bank.at(0)
    with pytest.raises(ValueError, match="source authority"):
        bank.counts()
    with pytest.raises(ValueError, match="source authority"):
        _ = bank.represented_steps


def test_prefix_to_cylinder_closed_form_is_explicit_not_fabricated() -> None:
    with DoubleReverseTerm(196, 64) as term:
        form = term.temporal_closed_form()
        assert form.phase_in is None  # Original seed is outside the cylinder.
        assert form.affine_gain is None
        assert form.prefix_steps == 16
        assert form.entry_value == 173488
        assert form.suffix_steps == 48
        assert form.suffix_phase_in == form.suffix_phase_out == 0
        assert form.suffix_affine_gain is not None
        assert form.suffix_affine_gain == 160**12
        assert form.suffix_affine_shift is not None
        assert form.target == (
            form.suffix_affine_gain * form.entry_value + form.suffix_affine_shift
        )
        assert collect_ledger_metrics(term.resource_ledger).resource_audit_complete == 1
    with DoubleReverseTerm(196, 64) as term:
        form = term.temporal_closed_form(modulus=97)
        assert form.prefix_steps == 16
        assert form.suffix_affine_gain is not None
        assert form.suffix_affine_gain == pow(160, 12, 97)
        assert form.entry_value is not None
        assert form.suffix_affine_shift is not None
        assert (
            form.suffix_affine_gain * form.entry_value + form.suffix_affine_shift
        ) % 97 == form.target
    with DoubleReverseTerm(50, 2) as term:
        form = term.temporal_closed_form()
        assert form.suffix_affine_gain is None


def test_temporal_grammar_cli_does_not_build_endpoint(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def forbid(_term: DoubleReverseTerm) -> None:
        raise AssertionError("periodic temporal bank rebuilt the complete endpoint")

    monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", forbid)
    monkeypatch.setattr(cli_render, "render_value", forbid)
    seed = "17" + "48" * 30 + "88"
    assert (
        cli.main(
            [
                "2rev10",
                "--seed",
                seed,
                "--nth",
                "20",
                "--no-value",
                "--info",
                "temporal.grammar",
                "--temporal-grammar-position",
                "20",
                "--temporal-grammar-period",
                "2",
                "--format",
                "json",
            ]
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)["info"]["temporal.grammar"]
    assert result["status"] == "available"
    assert result["f_steps"] == result["represented_steps"] == 10
    assert result["counts"]["gt_high"] > 0
    assert result["left_region"] == [10, 31]
    assert result["right_region"] == [33, 54]
    assert result["source_width"] == 64
    assert result["position_unit"] == "entry_outer_to_inner_pair"
    assert result["region_unit"] == "entry_source_half_open_digits"


def test_bad_boundary_cannot_authorize_protected_grammar() -> None:
    with (
        DoubleReverseTerm(0, 20) as term,
        pytest.raises(UncertifiedPointedStencilError),
    ):
        term.protected_temporal_bank(3, period=2)


def test_billion_digit_slp_period_and_temporal_word_are_pumped() -> None:
    arena = SLPArena()
    source = arena.concat_many(
        (
            arena.word((1, 7)),
            arena.repeat(arena.terminal(3), 10**9),
            arena.word((8, 8)),
        )
    )
    bank = protected_periodic_bank(arena, source, 0, 500, 100, 1)
    assert bank.represented_steps == 100
    assert bank.repeat_count == 50
    assert len(bank.motif) == 2
    assert bank.counts()["lt_high"] == 100
    assert bank.counts()["gt_high"] == 0
    assert bank.moore_classes is not None
    assert bank.moore_classes["joint"] < 3
    assert len(arena.nodes) < 20
    with pytest.raises(ValueError, match="certified"):
        protected_periodic_bank(arena, source, 2, 500, 100, 1)


@pytest.mark.parametrize(
    "full_grid",
    (False, pytest.param(True, marks=pytest.mark.validation)),
)
def test_exact_pair_oracle_matches_full_term_without_materializing_it(
    full_grid: bool,
) -> None:
    # Unit coverage keeps both sides of the 63/64 boundary across two seeds;
    # validation retains the full five-seed Cartesian grid.
    depths = (18, 63, 64, 100)
    seeds = (196, 12, 173488, 174388, 1768742) if full_grid else (196, 173488)
    for seed in seeds:
        checkpoints: dict[int, str] = {}
        x = seed
        for current_depth in range(1, max(depths) + 1):
            x = literal_t(x)
            if current_depth in depths:
                checkpoints[current_depth] = str(x)
        for depth in depths:
            word = checkpoints[depth]
            with DoubleReverseTerm(seed, depth) as term:
                for pair_position in range(min(4, len(word) // 2)):
                    pair = term.exact_temporal_pair(pair_position)
                    expected = (int(word[pair_position]), int(word[-1 - pair_position]))
                    pair_sum = sum(expected)
                    assert pair.digits == expected
                    assert pair.pair == pair_sum
                    assert pair.gt_high == int(pair_sum >= 15)
                    assert pair.eq == int(pair_sum == 9)
                assert term.published_image is None
                assert (
                    collect_ledger_metrics(term.resource_ledger).resource_audit_complete
                    == 1
                )


def test_pointed_pairs_reuse_the_owner_issued_prefix_without_endpoint(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbid_endpoint(_term: DoubleReverseTerm) -> None:
        raise AssertionError("pointed pair constructed the complete endpoint")

    with DoubleReverseTerm(196, 64, max_steps=128) as term:
        monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", forbid_endpoint)
        first = term.exact_temporal_pair(1)
        prefix_steps = term.metrics()["double_reverse_pointed_border_entry_steps"]
        assert first.physical_prefix == 16
        assert prefix_steps == 16
        for position in (0, 2, 3):
            term.exact_temporal_pair(position)
        assert (
            term.metrics()["double_reverse_pointed_border_entry_steps"] == prefix_steps
        )
        assert term.published_image is None
        assert term.metrics()["double_reverse_pointed_stencil_publications"] == 8


def test_exact_pair_cli_observer(capsys: pytest.CaptureFixture[str]) -> None:
    assert (
        cli.main(
            [
                "2rev10",
                "--seed",
                "196",
                "--nth",
                "64",
                "--no-value",
                "--info",
                "spatial.pair-bank",
                "--spatial-pair-bank-position",
                "1",
                "--format",
                "json",
            ]
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)["info"]["spatial.pair-bank"]
    assert result["pair"] == 15
    assert result["gt_high"] == 1
    assert result["eq"] == 0
    assert result["physical_prefix"] == 16
    assert result["digits"] == [7, 8]


@pytest.mark.parametrize(
    ("phase", "upper", "lower"),
    ((0, "17", "88"), (1, "17", "42"), (2, "48", "42"), (3, "48", "88")),
)
def test_supplied_period_return_uses_both_physical_rays(
    phase: int, upper: str, lower: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("source-relative admission opened temporal children")

    monkeypatch.setattr(
        protected_temporal_bank_module, "advance_periodic_state", forbidden
    )
    motif = "0332966666667"
    other = "1533338466666" if phase == 3 else motif
    source = upper + motif * 70 + other * 70 + lower
    ticks, cut = 576, 350
    with DoubleReverseTerm(int(source), ticks, max_state_bits=16384) as term:
        bank = term.protected_temporal_bank(cut, period=13)
        assert bank.relative is not None and bank.relative.return_multiple == 26
        assert not (bank.motif or bank.prefix_frames or bank.suffix)
        assert term.published_image is None
        _assert_physical_bank(bank, source, phase, cut, ticks)


def test_supplied_return_refuses_bad_halo_and_nonreturning_word() -> None:
    motif = "0332966666667"
    for middle in ("0123456789012" * 50, motif * 7 + "5" + (motif * 43)[1:]):
        with DoubleReverseTerm(int("17" + middle + "88"), 82) as term:
            with pytest.raises(UncertifiedPointedStencilError):
                term.protected_temporal_bank(100, period=13)
            assert term.published_image is None


def test_two_oriented_halos_share_one_checked_128_slot_action() -> None:
    motif = "0" + "3" * 60 + "29" + "6" * 64 + "7"
    with DoubleReverseTerm(
        int("17" + motif * 10 + "88"), 288, max_state_bits=8192
    ) as term:
        bank = term.protected_temporal_bank(200, period=128)
        assert bank.relative is not None and bank.relative.left == bank.relative.right
        assert bank.relative.left_entry != bank.relative.right_entry
        counters = term.resource_ledger.counters
        assert counters["double_reverse_periodic_bank_relative_checks"] == 128
        assert counters["double_reverse_periodic_bank_relative_actions"] == 1
        assert counters.get("double_reverse_periodic_bank_temporal_states", 0) == 0
        with pytest.raises(ValueError):
            term.protected_temporal_bank(200, period=129)


@pytest.mark.parametrize(
    ("upper", "lower", "expected_phase"),
    (("17", "88", 0), ("17", "42", 1), ("48", "42", 2), ("48", "88", 3)),
)
@pytest.mark.parametrize("ray_case", ("both", "left", "right", "shifted"))
def test_three_phase_source_return_matches_physical_rays(
    upper: str,
    lower: str,
    expected_phase: int,
    ray_case: str,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("three-phase return opened temporal children")

    monkeypatch.setattr(
        protected_temporal_bank_module, "advance_periodic_state", forbidden
    )
    motif = ("1" + "99875611" + "11" + "99875611" * 2 + "111")[::-1]
    left = motif * 15 if ray_case != "right" else "3" * 450
    right_motif = motif[7:] + motif[:7] if ray_case == "shifted" else motif
    right = right_motif * 15 if ray_case != "left" else "3" * 450
    source = upper + left + right + lower
    ticks, cut = 180, 200
    with DoubleReverseTerm(int(source), ticks, max_state_bits=8192) as term:
        bank = term.protected_temporal_bank(cut, period=len(motif))
        assert bank.relative is not None
        assert bank.phase_in == expected_phase
        assert bank.relative.block_ticks == 3
        assert bank.relative.return_multiple == 90
        assert not (bank.motif or bank.prefix_frames or bank.suffix)
        expected_checks = 90 if ray_case in ("both", "shifted") else 91
        assert (
            term.resource_ledger.counters[
                "double_reverse_periodic_bank_relative_checks"
            ]
            == expected_checks
        )
        _assert_physical_bank(bank, source, bank.phase_in, cut, ticks)


def test_three_phase_return_grammar_cli_matches_literal_counts(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    motif = ("1" + "99875611" + "11" + "99875611" * 2 + "111")[::-1]
    source = "17" + motif * 60 + "88"
    arguments = [
        "2rev10",
        "--seed",
        source,
        "--nth",
        "800",
        "--max-state-bits",
        "16384",
        "--no-value",
        "--info",
        "temporal.grammar",
        "--temporal-grammar-position",
        "500",
        "--temporal-grammar-period",
        str(len(motif)),
        "--format",
        "json",
    ]

    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("three-phase return opened temporal children")

    monkeypatch.setattr(
        protected_temporal_bank_module, "advance_periodic_state", forbidden
    )
    original_frame = RelativePairAction.frame
    evaluated = 0

    def counted_frame(action: RelativePairAction, tick: int) -> PeriodicBankFrame:
        nonlocal evaluated
        evaluated += 1
        return original_frame(action, tick)

    monkeypatch.setattr(RelativePairAction, "frame", counted_frame)
    assert cli.main(arguments) == 0
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.grammar"]
    assert packet["relative"]["block_ticks"] == 3
    assert packet["represented_steps"] == 400
    assert packet["counts"]["carry_xor"] == 278
    assert evaluated == 0
    assert packet["prefix_frames"] == packet["motif"] == packet["suffix"] == []


@pytest.mark.parametrize("lengths", ((7, 13), (12, 18), (2, 8), (1, 1)))
def test_relative_crt_counts_include_every_partial_residue(
    lengths: tuple[int, int],
) -> None:
    from number_compiler.sequences.double_reverse.relative_bank_counts import (
        periodic_pair_weights,
    )

    lsize, rsize = lengths
    left = tuple((i * i + 3) % 10 for i in range(lsize))
    right = tuple((i * 3 + 7) % 10 for i in range(rsize))
    for extent in (1, lsize, rsize, lsize * rsize - 1, lsize * rsize + 7, 1001):
        expected = [0] * 19
        xor = 0
        for tick in range(extent):
            a = left[tick % lsize]
            b = right[tick % rsize]
            expected[a + b] += 1
            xor += (a >= 5) != (b >= 5)
        assert periodic_pair_weights(left, right, extent) == (expected, xor)


def test_three_phase_return_rejects_nonreturning_or_corrupt_halo() -> None:
    motif = ("1" + "99875611" + "11" + "99875611" * 2 + "111")[::-1]
    for middle in (
        "012345678901234567890123456789" * 30,
        motif * 10 + "9" + (motif * 20)[1:],
    ):
        with DoubleReverseTerm(
            int("17" + middle + "88"), 180, max_state_bits=8192
        ) as term:
            with pytest.raises(UncertifiedPointedStencilError):
                term.protected_temporal_bank(300, period=len(motif))
            assert term.published_image is None


def test_three_phase_miter_rejects_matching_single_sample() -> None:
    from number_compiler.sequences.double_reverse.relative_stencil import (
        checked_translation,
    )
    from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell

    word = tuple(map(int, "411116578991165789911116578991"))
    target = word
    for _ in range(3):
        target = tuple(
            stencil_cell(target[i - 1], digit, target[(i + 1) % len(target)])
            for i, digit in enumerate(target)
        )
    assert target[0] == word[-2]
    assert checked_translation(word, None) is None
