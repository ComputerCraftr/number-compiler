"""Exercise public seed dispatch from an isolated native or pure installation."""

import argparse
import json
import subprocess
import sys
from fractions import Fraction
from importlib.resources import files
from importlib.util import find_spec

from number_compiler import DoubleReverseTermQuery, NumberCompiler


def _cli(
    *args: str, expected: int = 0, family: str = "2rev10"
) -> subprocess.CompletedProcess[str]:
    result = subprocess.run(
        [sys.executable, "-B", "-I", "-m", "number_compiler", family, *args],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert result.returncode == expected, result
    return result


def _budget(*args: str) -> None:
    packet = json.loads(_cli(*args, expected=2).stdout)
    assert packet["status"] == "budget_exhausted"
    assert "value" not in packet and "info" not in packet


def _seeds(compiler: NumberCompiler) -> None:
    for seed, value in (
        ("1/7", "37/65"),
        ("1/6", "67/150"),
        ("1/3", "4/3"),
        ("13/11", "249/55"),
        ("1/2", "1/5"),
    ):
        assert compiler.nth_rational_double_reverse(Fraction(seed), 2) == Fraction(
            value
        )
        result = _cli("--seed", seed, "--nth", "2", "--format", "json")
        assert json.loads(result.stdout)["value"] == value
    for flag, bound in (
        ("--max-state-bits", "23"),
        ("--max-steps", "1"),
        ("--max-output-bits", "1"),
    ):
        _budget("--seed", "1/7", "--nth", "2", "--format", "json", flag, bound)
    from unittest.mock import patch

    from number_compiler.sequences.double_reverse import rational

    with patch.object(rational, "_decimal_step_proposal", return_value=(9, 0)):
        try:
            compiler.nth_rational_double_reverse(Fraction(1, 7), 2)
        except ValueError as error:
            assert "source digit" in str(error)
        else:
            raise AssertionError("malformed rational source proposal was accepted")
    assert compiler.nth_rational_double_reverse(Fraction(9, 9), 0) == 1
    assert compiler.nth_rational_double_reverse(
        Fraction(127, 2), 0, max_state_bits=7
    ) == Fraction(127, 2)
    assert (
        _cli("--seed", "127/2", "--nth", "0", "--max-state-bits", "7").stdout.strip()
        == "127/2"
    )
    assert _cli("--seed", "25", "--nth", "1").stdout.strip() == "104"
    assert _cli("--seed", "root(3,1/8)", "--nth", "2").stdout.strip() == "1/5"
    assert "requires --seed" in _cli("--nth", "1", expected=2).stderr
    _cli("--seed", "root(0,2)", "--nth", "0", expected=2)
    for source, degree, radicand, tick, digits in (
        ("sqrt(2)", 2, Fraction(2), 2, "56568520712941623"),
        ("root(3,2)", 3, Fraction(2), 0, "125992104989"),
        ("root(3,1/7)", 3, Fraction(1, 7), 0, "052275795857"),
    ):
        count = len(digits)
        expected = tuple(map(int, digits))
        band = (
            "--format",
            "json",
            "--info",
            "spatial.digit-band",
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            str(count),
        )
        args = ("--seed", source, "--nth", str(tick), *band)
        packet = json.loads(_cli(*args).stdout)
        assert packet["info"]["spatial.digit-band"]["digits"] == list(expected)
        assert (
            compiler.root_double_reverse_band(radicand, degree, tick, 0, count)
            == expected
        )
        if degree == 2:
            assert (
                compiler.sqrt_double_reverse_band(radicand, tick, 0, count) == expected
            )
        _budget(*args, "--max-output-bits", "1")
        _budget(*args, "--max-state-bits", "8")
        assert (
            "even physical tick"
            in _cli("--seed", source, "--nth", "1", *band, expected=2).stderr
        )
    assert (
        "even physical tick" in _cli("--seed", "1/7", "--nth", "1", expected=2).stderr
    )


def _reverse_add_roots() -> None:
    for root, rational, tick in (
        ("root(3,1/8)", "1/2", 1),
        ("root(3,1/8)", "1/2", 2),
        ("root(3,1/343)", "1/7", 2),
        ("sqrt(9801)", "99", 2),
    ):
        args = ("--nth", str(tick), "--format", "json")
        actual = json.loads(_cli("--seed", root, *args, family="reverse-add").stdout)
        expected = json.loads(
            _cli("--seed", rational, *args, family="reverse-add").stdout
        )
        assert actual["value"] == expected["value"]
    for source in ("root(3,2)", "120+pi"):
        result = _cli("--seed", source, "--nth", "1", family="reverse-add", expected=2)
        assert "supports exact rational seeds only" in result.stderr
    for flag, limit in (("--max-steps", "0"), ("--max-state-bits", "2")):
        _cli(
            "--seed",
            "root(3,1/8)",
            "--nth",
            "1",
            flag,
            limit,
            family="reverse-add",
            expected=2,
        )


def _cut_windows(compiler: NumberCompiler) -> None:
    assert (
        files("number_compiler.kernels")
        .joinpath("double_reverse_seed1_cut109_v1.json")
        .is_file()
    )
    from number_compiler.sequences.double_reverse.certified_rail_guard import (
        load_registered,
    )

    rail = load_registered()
    assert rail is not None
    assert rail.lookup(1, 2224, 1003) == 1
    # Independent decimal oracle within the interpreter's integer string limit.
    value = 1
    for tick in range(2801):
        decimal = str(value)
        if tick in (2223, 2224, 2225, 2226, 2227, 2368, 2416, 2512, 2799, 2800):
            term = compiler.project(
                DoubleReverseTermQuery(
                    tick, seed=1, max_steps=3000, max_state_bits=100000
                )
            )
            position = 108 if tick % 2 else len(decimal) - 109
            expected = tuple(map(int, decimal[::-1][position - 1 : position + 2]))
            assert term.digit(position) == expected[1]
            assert tuple(term.read_digit_band(position - 1, 3)) == expected
        value = 2 * int(decimal[::-1])


def _growing_edge() -> None:
    from unittest.mock import patch

    from number_compiler.sequences.double_reverse import (
        diagonal_c0_aperture,
        packed_c0_aperture,
    )
    from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
        C0_CELL_CAP,
        C0PointedDemand,
        C0PointedOwner,
    )

    owner = C0PointedOwner(
        C0PointedDemand(1, 16, 0, 4096, 32768), max_nodes=10000, max_cache_entries=20000
    )
    value = 1
    for tick in range(226):
        if tick in (213, 225):
            digits = str(value)[::-1]
            with (
                patch.object(
                    diagonal_c0_aperture,
                    "issue_diagonal_inlet",
                    side_effect=AssertionError,
                ),
                patch.object(
                    packed_c0_aperture,
                    "issue_packed_c0_aperture",
                    side_effect=AssertionError,
                ),
            ):
                result = owner.acquire_rail(tick, C0_CELL_CAP, window=(0, 7))
            assert result is not None and result.intact()
            assert result.current == bytes(map(int, digits[:7]))
            assert owner.ledger.counters["double_reverse_c0_growing_edge_actions"] == (
                1 if tick == 213 else 2
            )
            for count in (7, 8):
                packet = json.loads(
                    _cli(
                        "--seed",
                        "1",
                        "--nth",
                        str(tick),
                        "--no-value",
                        "--info",
                        "spatial.digit-band",
                        "--spatial-band-count",
                        str(count),
                        "--spatial-band-start",
                        "0",
                        "--format",
                        "json",
                    ).stdout
                )
                assert packet["info"]["spatial.digit-band"]["digits"] == digits[:count]
        value = 2 * int(str(value)[::-1])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("native", "pure"))
    mode = parser.parse_args().mode
    assert (find_spec("number_compiler.kernels._reflected_multiply") is not None) == (
        mode == "native"
    )
    compiler = NumberCompiler(shared_cache=False)
    _seeds(compiler)
    _reverse_add_roots()
    _cut_windows(compiler)
    _growing_edge()
    print(f"Passed {mode} exact seed API, CLI, refusals and cut windows")


if __name__ == "__main__":
    main()
