"""Exercise the optional transient leaf through the installed CLI entry."""

from __future__ import annotations

import contextlib
import io
import os
from collections.abc import Callable
from importlib import import_module
from importlib.metadata import distribution
from pathlib import Path
from random import Random
from types import ModuleType
from typing import cast
from unittest.mock import patch

from number_compiler.hashlife.execution.dyadic_return_transport import (
    balanced_residue_effect,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_transient_carry_sheet
from number_compiler.sequences.antihydra.arithmetic_images import (
    AntihydraArithmeticImageWorkspace,
)
from number_compiler.sequences.antihydra.mahler_transient_carry_sheet import (
    TransientFold,
    fold_transient_returns,
)


def check_balanced_native_leaf_lookup(
    module: ModuleType, run_leaf: Callable[[int, int], TransientFold]
) -> None:
    width = 256
    # The affine fixed point for (1, 0, 1, 0, 1, 0, 0, 1) repeats the
    # same low cylinder in the two 128-return children.
    correction = sum(3 ** (7 - i) << i for i in (0, 2, 4, 7))
    source = correction * pow(3**8 - 2**8, -1, 2**width) % 2**width
    native_calls: list[tuple[int, int]] = []

    def observe(value: int, ticks: int) -> TransientFold:
        native_calls.append((value, ticks))
        return run_leaf(value, ticks)

    with (
        patch.object(module, "antihydra_leaf", observe),
        patch.object(
            AntihydraArithmeticImageWorkspace,
            "transient_powered_effect",
            return_value=None,
        ),
        patch.object(
            mahler_transient_carry_sheet, "select_repeat_response", return_value=None
        ),
    ):
        for cylinder, expected_calls, hits in (
            (source, 1, 1),
            (source ^ (1 << 128), 2, 0),
        ):
            ledger = ResourceLedger()
            workspace = AntihydraArithmeticImageWorkspace(ledger, 0, shared_cache=False)
            native_calls.clear()
            try:
                effect = balanced_residue_effect(workspace, width, cylinder)
                current = cylinder
                delta = minimum = odd = 0
                for _ in range(width):
                    parity = current & 1
                    current = 3 * current // 2
                    delta += 2 - 3 * parity
                    minimum = min(minimum, delta)
                    odd += parity
                transfer = effect.transfer
                assert (
                    transfer.upper * cylinder + transfer.offset
                    == transfer.lower * current
                )
                assert (effect.delta, effect.minimum, effect.odd_steps) == (
                    delta,
                    minimum,
                    odd,
                )
                assert len(native_calls) == expected_calls
                assert (
                    ledger.counters.get(
                        "antihydra_arithmetic_balanced_effect_memo_hits", 0
                    )
                    == hits
                )
            finally:
                workspace.dispose()
            assert ledger.nodes == ledger.entries == 0


def main() -> None:
    native = import_module("number_compiler.kernels._cf_continuant")
    package = import_module("number_compiler")
    installed = distribution("number-compiler")
    assert installed.files is not None
    owned = {
        Path(str(installed.locate_file(item))).resolve() for item in installed.files
    }
    for module in (native, package):
        assert module.__file__ is not None and Path(module.__file__).resolve() in owned

    run_leaf = cast(Callable[[int, int], TransientFold], native.antihydra_leaf)
    os.environ.pop("NUMBER_COMPILER_ENABLE_ANTIHYDRA_LEAF", None)
    random = Random(56214)
    for case in range(256):
        horizon = case % 129
        source = (random.getrandbits(120) << 8) | case
        expected = fold_transient_returns(source, horizon)
        assert run_leaf(source, horizon) == expected
    for value, horizon in ((8, 129), (True, 8), (-1, 8), (1 << 249, 8)):
        try:
            run_leaf(value, horizon)
        except (TypeError, ValueError, OverflowError):
            pass
        else:
            raise AssertionError("native leaf accepted an invalid source or horizon")

    calls = 0

    def observe(value: int, ticks: int) -> TransientFold:
        nonlocal calls
        calls += 1
        assert 8 <= ticks <= 128
        return run_leaf(value, ticks)

    vars(native)["antihydra_leaf"] = observe
    (entry,) = installed.entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    for horizon in (63, 128, 255, 512, 1024, 2048, 4092):
        args = [
            "antihydra",
            "--nth",
            str(horizon),
            "--no-value",
            "--format",
            "json",
            "--info",
            "arithmetic.mahler",
        ]
        readings: list[str] = []
        for enable in ("0", "1"):
            os.environ["NUMBER_COMPILER_ENABLE_ANTIHYDRA_LEAF"] = enable
            with contextlib.redirect_stdout(io.StringIO()) as out:
                assert run(args, shared_cache=False) == 0
            readings.append(out.getvalue())
        assert readings[0] == readings[1]
    assert calls > 0
    issued = calls
    os.environ["NUMBER_COMPILER_ENABLE_ANTIHYDRA_LEAF"] = "0"
    wide = (1 << 249) + 11
    portable = fold_transient_returns(wide, 8)
    os.environ["NUMBER_COMPILER_ENABLE_ANTIHYDRA_LEAF"] = "1"
    assert fold_transient_returns(wide, 8) == portable and calls == issued
    with (
        contextlib.redirect_stdout(io.StringIO()),
        contextlib.redirect_stderr(io.StringIO()),
    ):
        assert run(["antihydra", "--nth", "4092", "--max-steps", "2"]) == 2
    assert calls == issued
    check_balanced_native_leaf_lookup(native, run_leaf)
    print(f"7 installed CLI packets and 256 leaf receipts exact, {calls} native calls")


if __name__ == "__main__":
    main()
