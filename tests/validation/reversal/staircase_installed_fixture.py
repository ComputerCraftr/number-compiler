"""Standalone installed-wheel staircase checks without test dependencies."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from importlib.util import find_spec
from pathlib import Path
from unittest.mock import patch

from number_compiler import DoubleReverseTermQuery, NumberCompiler
from number_compiler.arithmetic.automata import staircase_ring as ring
from number_compiler.kernels._native_build import CXX_STANDARD


def compile_oracle(name: str, destination: Path) -> None:
    source = Path(__file__).with_name(name + ".cpp")
    subprocess.run(
        [
            "c++",
            CXX_STANDARD,
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(source),
            "-o",
            str(destination),
        ],
        check=True,
        timeout=15,
    )


def main() -> None:
    mode = sys.argv[1]
    if mode not in ("native", "pure"):
        raise ValueError("expected native or pure")
    assert (find_spec("number_compiler.kernels._reverse_quotients") is not None) == (
        mode == "native"
    )
    sys.set_int_max_str_digits(0)
    h = 39_591_935
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        checkpoint = temp / "checkpoint"
        physical = temp / "physical"
        compile_oracle("staircase_checkpoint_oracle", checkpoint)
        compile_oracle("staircase_physical_oracle", physical)
        ticks = (*range(0, h, 4000), h)
        controls = (
            0,
            1,
            1999,
            2000,
            2001,
            3999,
            4000,
            4001,
            h - 1,
            h,
            h + 1,
            2 * h - 1,
        )
        run = subprocess.run(
            [str(checkpoint), "--ticks", *(str(t) for t in (*ticks, *controls))],
            capture_output=True,
            text=True,
            check=True,
            timeout=30,
        )
        oracle = {
            int(k): bytes(map(int, v))
            for k, v in (line.split() for line in run.stdout.splitlines())
        }
        packed = ring.checkpoint_data()
        assert packed is not None
        for i, tick in enumerate(ticks):
            chunk = packed[5 * i : 5 * i + 5]
            assert (
                bytes(d for byte in chunk for d in (byte >> 4, byte & 15))
                == oracle[tick]
            )
        for tick in controls:
            assert ring.checkpoint_terminal(tick) == oracle[tick]
        fake = temp / "corrupt" / "kernels"
        fake.mkdir(parents=True)
        (fake / "staircase_ring_checkpoints_v1.bin").write_bytes(packed + b"x")
        with patch.object(ring, "files", return_value=fake.parent):
            ring.checkpoint_data.cache_clear()
            try:
                assert ring.bounded_ring_terminal(-65, inverse_checkpoint=True) is None
                assert ring.bounded_ring_terminal(1) is not None
            finally:
                ring.checkpoint_data.cache_clear()
        result = subprocess.run(
            [str(physical)], capture_output=True, text=True, check=True, timeout=15
        )
        row, target = result.stdout.splitlines()
        assert target == "4" and row[4179:4188] == "765432109" and row[4188] != "8"
        compiler = NumberCompiler(shared_cache=False)
        try:
            issued = compiler.project(
                DoubleReverseTermQuery(
                    22, seed=int(row[::-1]), max_steps=100_000, max_state_bits=100_000
                )
            )
            assert issued.read_digit_band(4189, 1) == (4,)
            metrics = issued.execution_metrics()
            assert metrics is not None
            assert (
                dict(metrics.construction.reflected_strip_work or ()).get(
                    "staircase_band_hits", 0
                )
                == 0
            )
        finally:
            compiler.clear_powered_cache()
    ring_digits = "9876543210"
    seed = int(
        (
            "512966670"
            + "3" * 40
            + ring_digits[3:]
            + ring_digits * 59
            + ring_digits[:3]
            + "1"
        )[::-1]
    )
    cli = subprocess.run(
        [
            sys.executable,
            "-B",
            "-I",
            "-m",
            "number_compiler",
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            "130",
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-start",
            "150",
            "--spatial-band-count",
            "14",
            "--format",
            "json",
        ],
        capture_output=True,
        text=True,
        check=True,
        timeout=15,
    )
    packet = json.loads(cli.stdout)
    assert packet["info"]["spatial.digit-band"]["digits"] == "90803749149080"
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"][
            "reflected_strip_work"
        ]
    )
    assert work["staircase_checkpoint_hits"] == work["staircase_band_hits"] == 1
    print(
        json.dumps(
            {
                "mode": mode,
                "checkpoints": len(ticks),
                "seed1_digit": 4,
                "five_rev_band": "90803749149080",
            }
        )
    )


if __name__ == "__main__":
    main()
