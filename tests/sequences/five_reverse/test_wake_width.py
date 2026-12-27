"""Independent literal controls for the bounded source-owned width packet."""

from collections.abc import Callable
from types import SimpleNamespace

import pytest

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    WidthChannel,
)
from number_compiler.sequences.five_reverse import wake_width
from number_compiler.sequences.five_reverse.selected_width import selected_paired_width
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _literal_packet(
    seed: int,
    ticks: int = 12,
) -> tuple[bytes, bytes, int, int, int, int, tuple[tuple[int, ...], ...], str]:
    records: list[tuple[int, ...]] = []
    extent = 3 + 2 * ticks
    cells = 0
    examined = 0
    current = seed
    for _ in range(ticks):
        word = str(current)
        zeros = len(word) - len(word.rstrip("0"))
        before_low = bytes(int(d) for d in reversed(word[-extent:]))
        before_high = bytes(int(d) for d in word[:extent])
        inlet, adjacent, following = before_low[zeros : zeros + 3]
        birth = inlet // 2
        next_extent = extent - zeros - 1
        high_tail = before_high[next_extent - 1]
        low_tail = before_low[zeros + next_extent - int(birth != 0)]
        high_previous = before_high[next_extent - 2]
        low_previous = before_low[zeros + next_extent - 1 - int(birth != 0)]
        successor = 5 * int(word[::-1])
        target = str(successor)
        target_high = bytes(int(d) for d in target[:next_extent])
        target_low = bytes(int(d) for d in reversed(target[-next_extent:]))
        records.append(
            (
                len(word),
                len(target),
                zeros,
                inlet,
                adjacent,
                before_high[0],
                before_high[1],
                birth,
                before_high[0] // 2,
                following,
                target_high[0],
                target_high[1],
                target_low[0],
                target_low[1],
                high_tail,
                high_tail // 2,
                low_tail,
                low_tail // 2,
                target_low[2],
                target_low[3],
                target_low[4],
                high_previous,
                low_previous,
                target_high[-1],
                target_low[-1],
            )
        )
        cells += 2 * next_extent
        examined += 2 * (zeros + 1)
        current, extent = successor, next_extent
    word = str(current)
    return (
        bytes(int(d) for d in word[:extent]),
        bytes(int(d) for d in reversed(word[-extent:])),
        len(word),
        cells,
        examined,
        ticks,
        tuple(records),
        "none",
    )


def _install_packet(
    monkeypatch: pytest.MonkeyPatch,
    kernel: Callable[..., tuple[object, ...]],
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_WIDTH", "1")
    monkeypatch.setattr(wake_width, "reflected_decimal_edge_kernel", lambda: object())
    monkeypatch.setattr(
        wake_width,
        "reflected_multiply_module",
        lambda: SimpleNamespace(advance_five_width_edges=kernel),
    )


def test_wake_width_matches_literal_and_rejects_altered_port(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = int(("512966670" + "3" * 25 + "1" * 35)[::-1])
    packet = _literal_packet(seed)
    calls: list[int] = []

    def kernel(high: bytes, low: bytes, width: int, cap: int) -> tuple[object, ...]:
        assert len(high) == len(low) == 27
        assert width == len(str(seed)) and cap == width + 12
        calls.append(1)
        return packet

    _install_packet(monkeypatch, kernel)
    demand = LucasPhaseDemand(12)
    for channel in WidthChannel:
        result = selected_paired_width(
            seed, demand, channel, max_steps=12, max_state_bits=1024
        )
        current = seed
        total = 0
        for _ in range(12):
            target = 5 * int(str(current)[::-1])
            total += channel.select(len(str(target)) - len(str(current)))
            current = target
        assert result.residue_mod9 == total % 9
        assert result.physical_admission_steps == 12
    assert len(calls) == 3
    records = list(packet[6])
    changed = list(records[1])
    changed[3] = (changed[3] + 1) % 10
    records[1] = tuple(changed)
    packet = (*packet[:6], tuple(records), packet[7])
    with pytest.raises(ValueError, match="physical transition"):
        selected_paired_width(
            seed, demand, WidthChannel.WIDTH, max_steps=12, max_state_bits=1024
        )


def test_wake_width_experimental_and_short_gates_do_not_load_native(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def fail() -> None:
        pytest.fail("native edge loader was called")

    monkeypatch.setattr(wake_width, "reflected_decimal_edge_kernel", fail)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_WIDTH", "1")
    result = selected_paired_width(
        25801,
        LucasPhaseDemand(12),
        WidthChannel.WIDTH,
        max_steps=12,
        max_state_bits=1024,
    )
    assert result.residue_mod9 is None


def test_wake_width_uses_actual_high_face(monkeypatch: pytest.MonkeyPatch) -> None:
    seeds = [int(head + "3" * 50 + "076669215") for head in ("10", "19")]
    packets = {
        bytes(int(d) for d in str(seed)[:27]): _literal_packet(seed) for seed in seeds
    }

    def kernel(high: bytes, low: bytes, width: int, cap: int) -> tuple[object, ...]:
        return packets[high]

    _install_packet(monkeypatch, kernel)
    values = [
        selected_paired_width(
            seed,
            LucasPhaseDemand(12),
            WidthChannel.WIDTH,
            max_steps=12,
            max_state_bits=1024,
        ).residue_mod9
        for seed in seeds
    ]
    assert values == [3, 4]


@pytest.mark.parametrize("clearance", (23, 24, 25))
def test_second_wake_lap_requires_full_source_clearance(
    monkeypatch: pytest.MonkeyPatch, clearance: int
) -> None:
    seed = int(("512966670" + "3" * clearance + "1" * 100)[::-1])
    packet = _literal_packet(seed, 24)
    calls: list[int] = []

    def kernel(
        high: bytes, low: bytes, width: int, cap: int, ticks: int
    ) -> tuple[object, ...]:
        assert len(high) == len(low) == 3 + 2 * ticks == 51
        assert width == len(str(seed)) and cap == width + ticks and ticks == 24
        calls.append(ticks)
        return packet

    _install_packet(monkeypatch, kernel)
    demand = LucasPhaseDemand(24)
    result = selected_paired_width(
        seed, demand, WidthChannel.WIDTH, max_steps=24, max_state_bits=2048
    )
    if clearance < 25:
        assert result.residue_mod9 is None
        assert not calls
    else:
        current = seed
        for _ in range(24):
            current = 5 * int(str(current)[::-1])
        assert result.residue_mod9 == (len(str(current)) - len(str(seed))) % 9
        assert result.physical_admission_steps == 24
        assert calls == [24]


def test_second_wake_lap_charges_refused_attempt(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = int(("512966670" + "3" * 25 + "1" * 100)[::-1])
    full = _literal_packet(seed, 24)
    rows = full[6][:7]
    remaining = 51
    cells = scans = 0
    for row in rows:
        remaining -= row[2] + 1
        cells += 2 * remaining
        scans += 2 * (row[2] + 1)
    scans += 1
    packet = (b"", b"", 0, cells, scans, 8, rows, "halo")

    def kernel(
        high: bytes, low: bytes, width: int, cap: int, ticks: int
    ) -> tuple[object, ...]:
        return packet

    _install_packet(monkeypatch, kernel)
    with FiveReverseTerm(seed, 0, max_steps=24, max_state_bits=2048) as owner:
        result = owner.selected_pair_width(LucasPhaseDemand(24), WidthChannel.WIDTH)
        assert result.residue_mod9 is None
        assert result.physical_admission_steps == 8
        assert result.reason == "five-width edge halo refusal"
        assert owner.resource_ledger.counters["five_reverse_two_end_cells"] == cells
        assert (
            owner.resource_ledger.counters["five_reverse_two_end_source_digits"]
            >= scans
        )


def test_second_wake_lap_retains_the_actual_high_face(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    suffix = ("512966670" + "3" * 25)[::-1]
    seeds = [int(head + suffix) for head in ("1" * 100, "110" + "1" * 97)]
    packets = {
        bytes(int(d) for d in str(seed)[:51]): _literal_packet(seed, 24)
        for seed in seeds
    }

    def kernel(
        high: bytes, low: bytes, width: int, cap: int, ticks: int
    ) -> tuple[object, ...]:
        assert ticks == 24
        return packets[high]

    _install_packet(monkeypatch, kernel)
    widths = [
        selected_paired_width(
            seed,
            LucasPhaseDemand(24),
            WidthChannel.WIDTH,
            max_steps=24,
            max_state_bits=2048,
        ).residue_mod9
        for seed in seeds
    ]
    births = [
        selected_paired_width(
            seed,
            LucasPhaseDemand(24),
            WidthChannel.BIRTH,
            max_steps=24,
            max_state_bits=2048,
        ).residue_mod9
        for seed in seeds
    ]
    assert widths == [7, 8]
    assert births == [11 % 9, 12 % 9]
