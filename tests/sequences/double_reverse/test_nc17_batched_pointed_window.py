"""A shared causal cone agrees with independently requested source digits."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.temporal_hashlife import growth_ports


@pytest.mark.parametrize("seed", [1, 196, 2001, 99999])
@pytest.mark.parametrize("generation", [32, 64, 96])
def test_batched_center_window_matches_pointed_stencils(
    seed: int, generation: int
) -> None:
    with DoubleReverseTerm(seed, generation, max_state_bits=16384) as term:
        _, source = term.prepare_bank_source(max_prefix=32)
        engine = source.engine
        for f in sorted({0, 1, 3, min(8, source.f_steps), min(15, source.f_steps)}):
            left, right = growth_ports(source.phase, f)
            width = source.width_in + left + right
            count = min(width, 10)
            starts = {0, max(0, (width - count) // 2), width - count}
            for start in starts:
                observed = engine.pointed_window(
                    source.root, f, source.phase, start, count
                )
                if f == 0:
                    expected = tuple(
                        symbol_at(source.arena, source.root, i)
                        for i in range(start, start + count)
                    )
                else:
                    expected = tuple(
                        engine.pointed_stencil(source.root, f, source.phase, i).digit
                        for i in range(start, start + count)
                    )
                assert observed == expected


def test_batched_window_checks_its_complete_interval() -> None:
    with DoubleReverseTerm(196, 32, max_state_bits=16384) as term:
        _, source = term.prepare_bank_source(max_prefix=32)
        width = source.width_in + sum(growth_ports(source.phase, 0))
        with pytest.raises(IndexError):
            source.engine.pointed_window(source.root, 0, source.phase, width - 1, 2)
        with pytest.raises(ValueError):
            source.engine.pointed_window(source.root, 0, source.phase, 0, 19)


@pytest.mark.parametrize(
    ("seed", "generation", "start", "count", "chunks", "tile_bound", "power_bound"),
    (
        (196, 64, 4, 19, [18, 1], 6, 4),
        (123456789, 64, 1, 30, [18, 12], 17, 6),
        (12345678901234567890, 48, 2, 36, [18, 18], 12, 4),
    ),
)
def test_long_selected_band_reuses_two_checked_source_cones(
    seed: int,
    generation: int,
    start: int,
    count: int,
    chunks: list[int],
    tile_bound: int,
    power_bound: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse.temporal_hashlife import (
        DoubleReverseTemporalHashlife,
    )

    literal = seed
    for _ in range(generation):
        literal = 2 * int(str(literal)[::-1])
    expected = tuple(map(int, str(literal)[::-1][start : start + count]))
    calls: list[tuple[int, int]] = []
    original = DoubleReverseTemporalHashlife.pointed_window

    def counted(
        engine: DoubleReverseTemporalHashlife,
        root: int,
        steps: int,
        phase: int,
        begin: int,
        size: int,
    ) -> tuple[int, ...]:
        calls.append((begin, size))
        return original(engine, root, steps, phase, begin, size)

    def no_point(_term: DoubleReverseTerm, _position: int) -> int:
        raise AssertionError("long selected band fell back to individual digits")

    monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_window", counted)
    monkeypatch.setattr(DoubleReverseTerm, "digit", no_point)
    with DoubleReverseTerm(seed, generation, max_state_bits=4096) as term:
        assert term.read_digit_band(start, count) == expected
        assert [size for _, size in calls] == chunks
        assert calls[1][0] + calls[1][1] == calls[0][0]
        assert term.issued_completed_endpoint_root() is None
        work = term.resource_ledger.counters
        assert work["double_reverse_pointed_stencil_publications"] == count
        assert 0 < work["double_reverse_pointed_stencil_tiles"] <= tile_bound
        assert 0 < work["double_reverse_hashlife_power_chunks"] <= power_bound


@pytest.mark.parametrize("capped, start", ((True, 4), (False, 0)))
def test_long_selected_band_keeps_existing_guarded_fallback(
    capped: bool, start: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    original = DoubleReverseTerm.digit
    calls: list[int] = []

    def counted(term: DoubleReverseTerm, position: int) -> int:
        calls.append(position)
        return original(term, position)

    monkeypatch.setattr(DoubleReverseTerm, "digit", counted)
    with DoubleReverseTerm(
        196, 64, max_state_bits=4096, max_context_nodes=1_000_000 if capped else None
    ) as term:
        result = term.read_digit_band(start, 19)
        assert len(result) == 19
        assert calls == list(range(start, start + 19))


def test_long_selected_band_checks_entire_requested_extent(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse.temporal_hashlife import (
        DoubleReverseTemporalHashlife,
    )

    calls: list[int] = []
    original = DoubleReverseTemporalHashlife.pointed_window

    def counted(
        engine: DoubleReverseTemporalHashlife,
        root: int,
        steps: int,
        phase: int,
        start: int,
        count: int,
    ) -> tuple[int, ...]:
        calls.append(count)
        return original(engine, root, steps, phase, start, count)

    monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_window", counted)
    with DoubleReverseTerm(196, 64, max_state_bits=4096) as term:
        with pytest.raises(IndexError):
            term.read_digit_band(20, 19)
    assert calls == []
