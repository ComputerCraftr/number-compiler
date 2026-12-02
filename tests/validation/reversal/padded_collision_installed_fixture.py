"""Exercise the installed band owner over a long physical approach."""

from __future__ import annotations

import json
import sys
from importlib.util import find_spec
from pathlib import Path
from time import perf_counter
from typing import Never
from unittest.mock import patch

from number_compiler import DoubleReverseTermQuery, NumberCompiler
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.source_adapter import (
    DoubleReverseSourceAdapter,
)
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)


def forbidden(*args: object, **kwargs: object) -> Never:
    raise AssertionError("a protected band dispatched a child, row, or native action")


def append_background(prefix: int, count: int) -> int:
    power: int = 10**count
    return prefix * power + (power - 1) // 3


def short_literal() -> tuple[int, ...]:
    # Remove the approach and leave the same two isolated contacts, with
    # enough physical background to run both under ordinary integer reversal.
    inlet = (
        "2433"
        + "3" * 396
        + "0792"
        + "51666648"
        + "3" * 250
        + "51666648"
        + "3" * 250
        + "3371"
    )
    value = int(inlet[::-1])
    for _ in range(284):
        value = 2 * int(str(value)[::-1])
    start = 400 + 4 + 258 - 71
    return tuple(map(int, str(value)[::-1][start : start + 18]))


def main() -> None:
    package = find_spec("number_compiler")
    assert package is not None and package.origin is not None
    assert Path(package.origin).resolve().is_relative_to(Path(sys.prefix).resolve())
    extension = find_spec("number_compiler.kernels._reflected_multiply")
    assert (extension is not None) == (sys.argv[1] == "native")
    if extension is not None:
        assert extension.origin is not None
        assert (
            Path(extension.origin).resolve().is_relative_to(Path(sys.prefix).resolve())
        )
    expected = short_literal()
    assert expected == tuple(map(int, "514851485148330792"))
    clock = perf_counter()
    mover, approach = 40, 250_000
    blocks = approach + 71
    ticks = 4 * blocks
    seed = int("1733" + "3" * 50 + "84666615" + "3" * 250 + "84666615")
    seed = append_background(seed, 4 * approach)
    seed = seed * 10_000 + 2970
    seed = append_background(seed, mover - 4) * 10_000 + 3342
    start = mover + 4 + 4 * approach + 258 - blocks
    compiler = NumberCompiler(shared_cache=False)
    query = DoubleReverseTermQuery(
        ticks, seed=seed, max_steps=ticks, max_state_bits=6_000_000
    )
    setup = perf_counter() - clock
    clock = perf_counter()
    try:
        with (
            patch.object(DoubleReverseTerm, "prepare_endpoint", forbidden),
            patch.object(DoubleReverseTemporalHashlife, "pointed_window", forbidden),
            patch.object(DoubleReverseTemporalHashlife, "_cone_step", forbidden),
            patch.object(DoubleReverseSourceAdapter, "_apply_word", forbidden),
            patch(
                "number_compiler.sequences.double_reverse.source_adapter.try_native_root_endpoint",
                forbidden,
            ),
        ):
            term = compiler.project(query)
            admission = perf_counter() - clock
            before = term.execution_metrics()
            assert before is not None
            clock = perf_counter()
            assert term.read_digit_band(start, 18) == expected
            cold = perf_counter() - clock
            clock = perf_counter()
            assert term.read_digit_band(start + 1, 17) == expected[1:]
            warm = perf_counter() - clock
            after = term.execution_metrics()
            assert after is not None
            acquired = dict(before.construction.reflected_strip_work or ())
            work = dict(after.construction.reflected_strip_work or ())
            assert work["contact_admissions"] == 1
            assert work["contact_band_hits"] == 2
            assert work["contact_local_cells"] == acquired["contact_local_cells"]
            assert not after.construction.native_reverse_work
            print(
                json.dumps(
                    {
                        "ticks": ticks,
                        "digits": "".join(map(str, expected)),
                        "setup_seconds": setup,
                        "admission_seconds": admission,
                        "cold_band_seconds": cold,
                        "warm_band_seconds": warm,
                        "work": work,
                    }
                )
            )
    finally:
        compiler.clear_powered_cache()


if __name__ == "__main__":
    main()
