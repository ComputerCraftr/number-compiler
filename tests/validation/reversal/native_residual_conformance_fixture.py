"""Installed source-bound paired-cut controls over every odd return phase."""

from __future__ import annotations

import json
import os
import sys
from contextlib import ExitStack, redirect_stdout
from io import StringIO
from time import perf_counter
from unittest.mock import patch

from number_compiler.api import cli, number_api
from number_compiler.sequences.double_reverse import (
    c0_pointed_aperture,
    joined_cut_source,
    reflected_boundary_return,
    suffix_return_miter,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


def _forbidden(*_args: object, **_kwargs: object) -> None:
    raise AssertionError("the joined source opened a forbidden execution path")


def _query(tick: int, width: int) -> tuple[str, dict[str, object]]:
    args = [
        "2rev10",
        "--seed",
        "1",
        "--nth",
        str(tick),
        "--no-value",
        "--info",
        "spatial.digit-band",
        "--spatial-band-start",
        str(width - 415),
        "--spatial-band-count",
        "2",
        "--format",
        "json",
    ]
    with redirect_stdout(StringIO()) as output:
        status = cli.main(args)
    assert status == 0
    packet = json.loads(output.getvalue())
    assert packet["index"] == tick and packet["value"] is None
    return packet["info"]["spatial.digit-band"]["digits"], packet


def _advance(value: int) -> int:
    return 2 * int(str(value)[::-1])


def main() -> None:
    mode = sys.argv[1]
    if mode not in ("native", "pure"):
        raise ValueError("invalid installed mode")
    os.environ["NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY"] = (
        "1" if mode == "native" else "0"
    )
    sys.set_int_max_str_digits(0)
    compiler = number_api.NumberCompiler(
        max_context_nodes=10_000, max_cache_entries=20_000
    )
    owners: dict[int, c0_pointed_aperture.C0PointedOwner] = {}
    selected: dict[int, joined_cut_source.RailRead] = {}
    acquire = c0_pointed_aperture.C0PointedOwner.acquire_rail

    def capture(
        owner: c0_pointed_aperture.C0PointedOwner,
        target: int,
        max_cells: int,
        *,
        window: tuple[int, int] | None = None,
    ) -> joined_cut_source.RailRead | None:
        result = acquire(owner, target, max_cells, window=window)
        if result is not None:
            previous = owners.setdefault(owner.demand.generation, owner)
            assert previous is owner
            selected[owner.demand.generation] = result
        return result

    number = 1
    for _ in range(9967):
        number = _advance(number)
    source = str(number)
    first_pair = source[414] + source[413]
    started = perf_counter()
    with ExitStack() as stack:
        stack.enter_context(
            patch.object(number_api, "NumberCompiler", return_value=compiler)
        )
        stack.enter_context(
            patch.object(c0_pointed_aperture.C0PointedOwner, "acquire_rail", capture)
        )
        stack.enter_context(patch.object(DoubleReverseTerm, "__init__", _forbidden))
        stack.enter_context(
            patch.object(
                reflected_boundary_return, "prepare_joined_cut_415", _forbidden
            )
        )
        stack.enter_context(
            patch.object(
                reflected_boundary_return, "close_reflected_boundary", _forbidden
            )
        )
        if mode == "native":
            stack.enter_context(
                patch.object(suffix_return_miter, "select_suffix_return", _forbidden)
            )
        for phase in range(864):
            tick = 9967 + 2 * phase
            text = str(number)
            digits, _packet = _query(tick, len(text))
            assert digits == text[414] + text[413], (tick, digits, text[413:415])
            odd = selected[9967]
            even = selected[8710]
            joined = joined_cut_source.joined_projection(tick, odd, even)
            following = _advance(number)
            growth = len(str(following)) - len(text)
            low = (int(text[growth - 415]), int(text[growth - 416]))
            high = (int(text[413]), int(text[414]))
            assert (joined.width, joined.growth) == (len(text), growth)
            assert (joined.low_pair, joined.high_pair) == (low, high)
            assert (joined.low_incoming_carry, joined.high_incoming_carry) == (
                int(high[0] >= 5),
                int(low[1] >= 5),
            )
            number = _advance(following)
        huge = 9967 + 1728 * (10**100)
        distance = huge - 9
        width = 5 + 2 * (distance // 4) + max(0, distance % 4 - 2)
        digits, _ = _query(huge, width)
        assert digits == first_pair
        assert set(owners) == {8710, 9967}
        for owner in owners.values():
            assert owner.acquire_rail(owner.demand.generation, 0) is None
        odd, even = selected[9967], selected[8710]
        for altered_odd, altered_even in (
            (odd._replace(tick=odd.tick + 2), even),
            (odd, even._replace(tick=even.tick + 2)),
            (odd._replace(current_start=odd.current_start + 1), even),
            (odd._replace(units=odd.units ^ 1), even),
            (
                odd,
                even._replace(current=bytes((even.current[0] ^ 1,)) + even.current[1:]),
            ),
            (odd, even._replace(previous=even.previous[:-1])),
        ):
            try:
                joined_cut_source.joined_projection(huge, altered_odd, altered_even)
            except ValueError:
                pass
            else:
                raise AssertionError("altered physical seam was accepted")
        for owner in owners.values():
            checked_method = "_checked_cached"
            cached = getattr(owner, checked_method)()
            assert isinstance(cached, c0_pointed_aperture.PackedC0Point)
            aperture = cached.aperture
            phase = aperture.phase
            object.__setattr__(aperture, "phase", (phase + 1) % 4)
            try:
                try:
                    owner.acquire_rail(owner.demand.generation, 8 * 1024 * 1024)
                except ValueError:
                    pass
                else:
                    raise AssertionError("stale source provenance was accepted")
            finally:
                object.__setattr__(aperture, "phase", phase)
        native_hits = sum(
            owner.ledger.counters.get("double_reverse_c0_native_residuals", 0)
            for owner in owners.values()
        )
        if mode == "native":
            assert native_hits >= 1600, native_hits
        else:
            assert native_hits == 0
    print(
        json.dumps(
            {
                "mode": mode,
                "phases": 864,
                "native_residuals": native_hits,
                "seconds": perf_counter() - started,
                "huge_index": str(huge),
            }
        )
    )


if __name__ == "__main__":
    main()
