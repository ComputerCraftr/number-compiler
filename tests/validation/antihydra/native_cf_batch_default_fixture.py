"""Check the installed default CF checkpoint against its exact fallback."""

from __future__ import annotations

import contextlib
import io
import json
import os
import platform
import sys
from importlib import import_module
from importlib.metadata import distribution
from importlib.util import find_spec
from pathlib import Path
from typing import Any, cast
from unittest.mock import patch

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_continued_fraction_cylinder as cf
from number_compiler.sequences.antihydra.mahler_cf_fractional_path import FractionalPath

_DYADIC = "NUMBER_COMPILER_ENABLE_CF_DYADIC"
_BATCH = "NUMBER_COMPILER_ENABLE_CF_BATCH"
_NATIVE_MODULE = "number_compiler.kernels._cf_continuant"


def main(expect_native: bool) -> None:
    expect_default = (
        expect_native
        and sys.platform == "darwin"
        and platform.machine().lower() in {"arm64", "aarch64"}
    )
    for flag in ("RECIPROCAL", "CONTINUANT", "PREFIX_CURSOR", "PREPARED_PREFIX"):
        os.environ.pop("NUMBER_COMPILER_ENABLE_CF_" + flag, None)
    installed = distribution("number-compiler")
    native: Any = None
    if expect_native:
        native = import_module(_NATIVE_MODULE)
        assert native.__file__ is not None
        assert any(
            Path(str(installed.locate_file(item))).resolve()
            == Path(native.__file__).resolve()
            for item in installed.files or ()
        )
    else:
        assert find_spec(_NATIVE_MODULE) is None

    (entry,) = installed.entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    calls = 0
    if native is not None:
        original = native.fractional_batch

        def observed(low: int, high: int, limit: int) -> object:
            nonlocal calls
            calls += 1
            return original(low, high, limit)

        native.fractional_batch = observed

    def invoke(horizon: int, cap: int) -> tuple[int, dict[str, object]]:
        with contextlib.redirect_stdout(io.StringIO()) as output:
            code = cast(
                int,
                run(
                    [
                        "antihydra",
                        "--nth",
                        "0",
                        "--no-value",
                        "--format",
                        "json",
                        "--info",
                        "arithmetic.continued-fraction",
                        "--safety-horizon",
                        str(horizon),
                        "--continued-fraction-max-coefficients",
                        str(cap),
                    ],
                    shared_cache=False,
                ),
            )
        return code, cast(dict[str, object], json.loads(output.getvalue()))

    for horizon, cap in (
        (63, 20000),
        (1023, 20000),
        (1024, 127),
        (1024, 128),
        (1024, 136),
        (2048, 269),
        (4096, 539),
        (4096, 540),
    ):
        os.environ[_DYADIC] = os.environ[_BATCH] = "0"
        expected = invoke(horizon, cap)
        os.environ.pop(_DYADIC)
        os.environ.pop(_BATCH)
        before = calls
        actual = invoke(horizon, cap)
        assert actual == expected, (horizon, cap)
        admitted = horizon >= 1024 and cap >= 128
        assert (calls > before) == (expect_default and admitted), (horizon, cap, calls)
        if horizon == 4096:
            assert actual[0] == (3 if cap == 539 else 0)

    if native is not None:
        os.environ.pop(_DYADIC, None)
        os.environ.pop(_BATCH, None)
        fallback = invoke(1024, 136)
        before = calls
        with patch.object(cf, "native_continuant_module", return_value=None):
            assert invoke(1024, 136) == fallback
            assert calls == before

        with patch.object(cf, "system_platform", "linux"):
            assert invoke(1024, 136) == fallback
            assert calls == before
            os.environ[_DYADIC] = os.environ[_BATCH] = "1"
            assert invoke(1024, 136) == fallback
            assert calls > before
            os.environ.pop(_DYADIC)
            os.environ.pop(_BATCH)
        before = calls
        os.environ[_BATCH] = "0"
        assert invoke(1024, 136) == fallback
        assert calls == before
        os.environ.pop(_BATCH)

        os.environ[_DYADIC] = os.environ[_BATCH] = "1"
        with patch.object(
            FractionalPath,
            "extend",
            side_effect=AssertionError("the admitted checkpoint replayed branch ticks"),
        ):
            assert invoke(1024, 136) == fallback

        for limit in (512, 1500, 3000, 6000, 10000):
            results: list[object] = []
            for enabled in (False, True):
                if enabled:
                    os.environ[_DYADIC] = os.environ[_BATCH] = "1"
                else:
                    os.environ[_DYADIC] = os.environ[_BATCH] = "0"
                budgeted = ResourceLedger(max_nodes=limit)
                try:
                    value: object = cf.continued_fraction_cylinder(
                        1024, 136, ledger=budgeted, shared_cache=False
                    )
                except BlockContextBudgetExceeded as error:
                    value = type(error)
                assert budgeted.nodes == budgeted.entries == 0
                results.append(value)
            assert results[0] == results[1], limit

        os.environ[_DYADIC] = os.environ[_BATCH] = "1"

        def interrupted(*_args: object) -> object:
            raise KeyboardInterrupt

        native.fractional_batch = interrupted
        ledger = ResourceLedger()
        try:
            cf.continued_fraction_cylinder(1024, 136, ledger=ledger)
        except KeyboardInterrupt:
            pass
        else:
            raise AssertionError("native interruption was not propagated")
        assert ledger.nodes == ledger.entries == 0
    print("exact installed CF packets, default calls, fallback and cleanup verified")


if __name__ == "__main__":
    main(sys.argv[1] == "native")
