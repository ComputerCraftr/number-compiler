"""Installed public fixed-cut products against an independent literal fold."""

from __future__ import annotations

import contextlib
import io
import json
import os
import sys
from importlib.metadata import distribution
from typing import cast
from unittest.mock import patch

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys.antihydra import (
    MAHLER_CF_TEMPORAL_DYADIC_ROWS,
)
from number_compiler.sequences.antihydra import mahler_cf_temporal_band as temporal


def literal(
    exponent: int,
    cut: int,
    width: int,
    rows: int,
    modulus: int,
    *,
    diagonal: bool = False,
) -> list[list[int]]:
    a, b, c, d = 1, 0, 0, 1
    decimal_modulus = int(10**cut)
    scale = int(10 ** (cut - width))
    for row in range(rows):
        value = pow(5, exponent + row, decimal_modulus) // scale
        for digit in f"{value:0{width}d}":
            coefficient = int(digit) + 1
            a, b, c, d = (
                (a * coefficient + b) % modulus,
                a,
                (c * coefficient + d) % modulus,
                c,
            )
        if diagonal:
            decimal_modulus *= 10
            scale *= 10
    return [[a, b], [c, d]]


def _matrix_and_work(output: str) -> tuple[object, dict[str, int]]:
    response = cast(dict[str, object], json.loads(output))
    info = cast(dict[str, object], response["info"])
    packet = cast(dict[str, object], info["arithmetic.continued-fraction"])
    assert packet["work_schema_version"] == 3
    return packet["matrix"], cast(dict[str, int], packet["work"])


def _check_source_context_action() -> None:
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlock,
        Pow5OrderedBlockSource,
    )

    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger) as source:
        block = source.next_block(8, 100)
        baseline = (2, 1, 1, 0)
        with (
            block.context_action(((0, 1), (1, 2)), baseline) as left,
            block.context_action(((3, 3),), baseline) as right,
            patch.object(
                Pow5OrderedBlock,
                "segment",
                side_effect=AssertionError("lower source reopened"),
            ),
            left.then(right) as action,
        ):
            assert action.project((7, 1, 1, 0)) == (18, 14, 21, 1)
            assert ledger.counters["mahler_cf_context_actions"] == 3
            assert ledger.counters["mahler_cf_context_lower_folds"] == 3
            assert ledger.counters["mahler_cf_context_lift_projections"] == 1
            try:
                action.project((3, 1, 1, 0))
            except ValueError:
                pass
            else:
                raise AssertionError("foreign receiving phase was admitted")
    assert ledger.nodes == ledger.entries == 0


def _check_source_temporal_weighted_action() -> None:
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlockSource,
    )

    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.row_digits(4, max_bits=100)
        block = source.next_block(1, 100, prefix_limit=1)
        with block.temporal_weighted_action() as action:
            with patch(
                "number_compiler.sequences.antihydra.mahler_cf_temporal_weight."
                "settled_interval",
                side_effect=AssertionError("weighted prefix reopened source rows"),
            ):
                assert action.prefix(8).endpoint == (15, 9, 6, 12)
                assert action.prefix(1200).coefficients[3] == (0, 20, 0, 5)
                assert action.prefix(6000).coefficients == ((0, 0, 0, 0),) * 4
                result = action.prefix(6000 * 10**90 - 3)
                assert result.coefficients[3] == (5, 15, 11, 20)
                assert result.joins < 32
            source.next_block(1, 100, prefix_limit=1)
            try:
                action.prefix(8)
            except ValueError as error:
                assert "stale or foreign" in str(error)
            else:
                raise AssertionError("weighted prefix accepted a stale source")
    assert ledger.nodes == ledger.entries == 0


def main() -> None:
    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    _check_source_context_action()
    _check_source_temporal_weighted_action()

    def demand_band(
        band: tuple[int, int, int, int],
        modulus: int,
        *,
        max_terms: int,
        forbid_source: bool = False,
        expect_dyadic: bool = False,
    ) -> dict[str, int]:
        args = [
            "antihydra",
            "--nth",
            "0",
            "--no-value",
            "--format",
            "json",
            "--info",
            "arithmetic.continued-fraction",
            "--continued-fraction-temporal-band",
            ",".join(map(str, band)),
            "--modulus",
            str(modulus),
            "--max-observer-terms",
            str(max_terms),
        ]
        source_guard = (
            patch.object(
                temporal,
                "pow",
                side_effect=AssertionError("source opened"),
                create=True,
            )
            if forbid_source
            else contextlib.nullcontext()
        )
        dyadic_rows = 0
        bump = ResourceLedger.bump

        def record(ledger: ResourceLedger, counter: str, amount: int = 1) -> None:
            nonlocal dyadic_rows
            if counter == MAHLER_CF_TEMPORAL_DYADIC_ROWS:
                dyadic_rows += amount
            bump(ledger, counter, amount)

        output = io.StringIO()
        with (
            contextlib.redirect_stdout(output),
            source_guard,
            patch.object(ResourceLedger, "bump", record),
        ):
            assert run(args, shared_cache=False) == 0
        if expect_dyadic:
            assert dyadic_rows == band[3]
        matrix, work = _matrix_and_work(output.getvalue())
        assert matrix == literal(*band, modulus)
        return work

    # The settled cut-four source owns its inlet and alternating suffix.
    with patch.object(
        temporal,
        "fold_temporal_rows",
        side_effect=AssertionError("admitted cut-four action opened rows"),
    ):
        for modulus in (5, 25):
            for exponent in range(4, 8):
                for rows in (16, 17):
                    work = demand_band(
                        (exponent, 4, 4, rows),
                        modulus,
                        max_terms=4096,
                        forbid_source=True,
                    )
                    assert work["rows"] == work["digits"] == 0
                    assert work["matrix_joins"] > 0

    for modulus, group in ((5, 60), (25, 300)):
        period = 4 * group
        for width in (1, 2, 3):
            for rows in (
                0,
                1,
                period // 2 - 1,
                period // 2,
                period // 2 + 1,
                period - 2,
                period - 1,
                period,
            ):
                identity = rows in (0, period)
                work = demand_band(
                    (11, 4, width, rows),
                    modulus,
                    max_terms=4096,
                    forbid_source=identity,
                )
                if identity:
                    assert work == {
                        "rows": 0,
                        "digits": 0,
                        "digit_folds": 0,
                        "matrix_joins": 0,
                    }
                elif rows in (period - 2, period - 1):
                    assert work["rows"] == period - rows
                    assert work["digits"] == (period - rows) * width

    work = demand_band((4, 4, 2, 19), 25, max_terms=4096)
    assert work == {"rows": 4, "digits": 8, "digit_folds": 8, "matrix_joins": 4}

    # Exercise the settled clipped rational inlet through the installed CLI.
    # Its dyadic phase is source-derived and retains the discarded carry.
    for modulus in (5, 25):
        work = demand_band(
            (1000, 18, 4, 100), modulus, max_terms=400, expect_dyadic=True
        )
        assert work == {
            "rows": 100,
            "digits": 400,
            "digit_folds": 400,
            "matrix_joins": 0,
        }

    def demand_rotor(
        exponent: int,
        rows: int,
        phase: str,
        modulus: int,
        *,
        cut: int = 4,
        width: int = 4,
        opened_rows: int | None = None,
    ) -> dict[str, object]:
        args = [
            "antihydra",
            "--nth",
            "0",
            "--no-value",
            "--format",
            "json",
            "--info",
            "arithmetic.continued-fraction",
            "--continued-fraction-temporal-band",
            f"{exponent},{cut},{width},{rows}",
            "--continued-fraction-rotor",
            phase,
            "--modulus",
            str(modulus),
        ]
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            assert run(args, shared_cache=False) == 0
        response = json.loads(output.getvalue())
        packet = response["info"]["arithmetic.continued-fraction"]
        assert packet["matrix"] == literal(exponent, cut, width, rows, modulus)
        if opened_rows is not None:
            assert packet["work"]["rows"] == opened_rows
            assert packet["work"]["digit_folds"] == width * opened_rows
        return cast(dict[str, object], packet["rotor"])

    for exponent, phase, defect in ((5, "1,7,3,1,3", -33), (4, "8,13,3,1,3", 28)):
        for modulus in (5, 25):
            rotor = demand_rotor(exponent, 3, phase, modulus)
            assert rotor["signed_defect"] == defect
            assert rotor["matched_rows"] == 1
            assert rotor["first_exit_exponent"] == exponent + 1
            assert rotor["physical_digits"] == 11
            assert rotor["rotor_digits"] == 1

    matching = demand_rotor(5, 3, "125,1001,3,1,3", 25)
    assert matching["matched_rows"] == 3
    assert matching["first_exit_exponent"] is None

    wrap_rows = 240
    phase_unit = 5**wrap_rows
    with (
        patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT": "1"}),
        patch(
            "number_compiler.sequences.antihydra.mahler_cf_relative_cut4.cut4_action",
            side_effect=AssertionError("identity wrap opened its endpoint action"),
        ),
    ):
        wrapped = demand_rotor(
            4,
            wrap_rows,
            f"{phase_unit},{2 * phase_unit - 1},1,1,{wrap_rows}",
            5,
            opened_rows=0,
        )
    assert wrapped["matched_rows"] == wrap_rows
    assert wrapped["matrix_joins"] == 0

    for band in ("5,4,4,4", "9,6,5,4"):
        wrong_drive = [
            "antihydra",
            "--nth",
            "0",
            "--no-value",
            "--format",
            "json",
            "--info",
            "arithmetic.continued-fraction",
            "--continued-fraction-temporal-band",
            band,
            "--modulus",
            "25",
            "--continued-fraction-rotor",
            "2,13,3,1,4",
        ]
        output = io.StringIO()
        with (
            patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT": "1"}),
            patch(
                "number_compiler.sequences.antihydra.mahler_cf_alternate_inlet."
                "alternate_inlet_product",
                side_effect=AssertionError("invalid inlet reached the ordered action"),
            ),
            contextlib.redirect_stdout(output),
        ):
            assert run(wrong_drive, shared_cache=False) == 3
        refused = json.loads(output.getvalue())["info"]["arithmetic.continued-fraction"]
        assert refused["status"] == "unavailable"
        assert refused["reason"] == "rotor drive does not match the physical source"
        assert refused["work"]["digits"] == 0

    phase_unit = int(5**126)
    rotor = demand_rotor(5, 128, f"{phase_unit},{8 * phase_unit + 1},3,1,128", 25)
    assert rotor["matched_rows"] == 127
    assert rotor["first_exit_exponent"] == 132
    probes = rotor["threshold_probes"]
    assert type(probes) is int and probes <= 12

    clipped_rows = 289
    phase_unit = int(5 ** (clipped_rows - 2))
    with (
        patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT": "1"}),
        patch(
            "number_compiler.sequences.antihydra.mahler_cf_rational_rotor._zip_rows",
            side_effect=AssertionError(
                "source-certified rotor prefix replayed its rows"
            ),
        ),
    ):
        rotor = demand_rotor(
            9,
            clipped_rows,
            f"{phase_unit},{8 * phase_unit + 1},3,1,{clipped_rows}",
            25,
            cut=8,
            width=8,
            opened_rows=33,
        )
    assert rotor["matched_rows"] == 288
    assert rotor["first_exit_exponent"] == 9 + 288

    # Start at phase three and exit at phase two in a sixteen-row source.
    # These arbitrary cuts need the exact ordered inverse, including its sign.
    exponent, cut, width, clipped_rows = 9, 6, 5, 128
    phase_unit = int(5 ** (clipped_rows - 2))
    with (
        patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT": "1"}),
        patch(
            "number_compiler.sequences.antihydra.mahler_cf_rational_rotor._zip_rows",
            side_effect=AssertionError("alternate inlet replayed the matched rows"),
        ),
    ):
        for modulus in (5, 25):
            for sign in (-1, 1):
                proposal = f"{phase_unit},{8 * phase_unit + sign},3,1,{clipped_rows}"
                issued = demand_rotor(
                    exponent,
                    clipped_rows,
                    proposal,
                    modulus,
                    cut=cut,
                    width=width,
                    opened_rows=1,
                )
                assert issued["matched_rows"] == clipped_rows - 1
                assert issued["first_exit_exponent"] == exponent + clipped_rows - 1
                assert issued["prefix_matrix"] == literal(
                    exponent, cut, width, clipped_rows - 1, modulus
                )
                assert isinstance(issued["signed_defect"], int)
                assert sign * issued["signed_defect"] > 0

    # The second half of this actual 5^n suffix period is an authenticated
    # ±5 leading lift. The consumer should fold only the first half.
    old = os.environ.get("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT")
    os.environ["NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT"] = "1"
    try:
        work = demand_band((11, 8, 8, 289), 25, max_terms=4096)
        from number_compiler import kernels

        native = kernels.native_continuant_module()
        terminal = getattr(native, "settled_mod25_period", None)
        hits: list[tuple[int, ...]] = []

        class ObservedTerminal:
            @staticmethod
            def settled_mod25_period(*args: int) -> object:
                hits.append(args)
                assert callable(terminal)
                return terminal(*args)

        if sys.argv[1] == "native":
            assert callable(terminal)
        else:
            assert terminal is None
        with patch.object(
            kernels,
            "native_continuant_module",
            return_value=ObservedTerminal if callable(terminal) else None,
        ):
            bounded = demand_band((14, 11, 10, 1024), 25, max_terms=2560)
        assert len(hits) == int(callable(terminal))
        assert bounded["rows"] == 256
        assert bounded["digits"] == 2560
    finally:
        if old is None:
            del os.environ["NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT"]
        else:
            os.environ["NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT"] = old
    assert work == {"rows": 32, "digits": 256, "digit_folds": 256, "matrix_joins": 8}

    # This request crosses the half period but stays below the full period.
    work = demand_band((13, 13, 1, 3000), 5, max_terms=3000)
    assert work["rows"] == 1024
    assert work["digits"] == 1024


def check_ordered_diagonal() -> None:
    from number_compiler.resources.process_cache import (
        ProcessCache,
        temporary_process_cache,
    )
    from number_compiler.sequences.antihydra import mahler_continued_fraction as cf

    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    first, following = (256, 64, 32, 32), (257, 65, 32, 31)
    cache = ProcessCache()

    def demand(band: tuple[int, int, int, int]) -> None:
        output = io.StringIO()
        args = [
            "antihydra",
            "--nth",
            "0",
            "--no-value",
            "--format",
            "json",
            "--info",
            "arithmetic.continued-fraction",
            "--continued-fraction-band",
            ",".join(map(str, band)),
        ]
        with contextlib.redirect_stdout(output):
            assert run(args) == 0
        packet = json.loads(output.getvalue())["info"]["arithmetic.continued-fraction"]
        # This modulus exceeds the entire literal product.
        assert packet["matrix"] == literal(
            *band, 10 ** (2 * band[2] * band[3]), diagonal=True
        )

    try:
        with temporary_process_cache(cache):
            demand(first)
            with (
                patch.object(
                    cf,
                    "pow",
                    side_effect=AssertionError("opened full source"),
                    create=True,
                ),
                patch.object(
                    cf,
                    "compile_dyadic_ordered_band",
                    side_effect=AssertionError("opened child or native product"),
                ),
            ):
                demand(following)
            assert cache.stats().hits >= 1
            demand((257, 65, 31, 31))
            demand((4097, 17, 3, 11))
            demand(((1 << 4090) + 37, 21, 5, 9))
    finally:
        cache.reset()


if __name__ == "__main__":
    if sys.argv[2:] == ["diagonal"]:
        check_ordered_diagonal()
    else:
        main()
