"""Native one-pair interior and port order against independent digit laws."""

import json
import subprocess
import sys
from itertools import product
from pathlib import Path
from random import Random
from typing import Literal, cast

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler import kernels
from number_compiler.sequences.double_reverse import open_h_pair, periodic_h_response
from tests.support.installed_wheel_fixture import (
    fixture_command,
    installed_interpreter,
    run_installed_console,
)
from tests.support.private_attributes import private_test_attribute


def _oracle(a: int, b: int, c: int, base: int, multiplier: int) -> tuple[int, int]:
    divisor = base // multiplier
    before = multiplier * (b % divisor) + a // divisor
    after = multiplier * (c % divisor) + b // divisor
    digit = (multiplier * (before % divisor) + after // divisor) % base
    port = (
        (b // divisor * multiplier + after // divisor) * divisor + b % divisor
    ) * divisor + before % divisor
    return digit, port


def _encode(digits: bytes, radix: int) -> int:
    value = 0
    for digit in digits:
        value = value * radix + digit
    return value


def _literal(digits: bytes, radix: int, multiplier: int, pairs: int) -> bytes:
    row = digits
    for _ in range(pairs):
        output = bytearray()
        for left, middle, right in zip(row, row[1:], row[2:], strict=False):
            output.append(_oracle(left, middle, right, radix, multiplier)[0])
        row = bytes(output)
    return row


@pytest.mark.validation
def test_open_pair_exact_windows_and_ordered_ports() -> None:
    native = pytest.importorskip("number_compiler.kernels._reflected_multiply")
    random = Random(516)
    for base, multiplier in ((6, 2), (6, 3), (10, 2), (10, 5), (14, 2)):
        for a, b, c in product(range(base), repeat=3):
            expected_one = _oracle(a, b, c, base, multiplier)
            assert native.open_even_h_pair(
                bytes((a, b, c)), base, multiplier, True
            ) == (
                bytes([expected_one[0]]),
                bytes([expected_one[1]]),
            )
        for width in (3, 4, 5, 6, 17, 128, 4098):
            window = bytes(random.randrange(base) for _ in range(width))
            expected_rows = [
                _oracle(a, b, c, base, multiplier)
                for a, b, c in zip(window, window[1:], window[2:], strict=False)
            ]
            digits, ports = native.open_even_h_pair(window, base, multiplier, True)
            assert digits == bytes(value for value, _ in expected_rows)
            assert ports == bytes(port for _, port in expected_rows)
            assert native.open_even_h_pair(window, base, multiplier, False) == (
                digits,
                b"",
            )


@pytest.mark.validation
@pytest.mark.parametrize(
    "source,base,multiplier,emit,error",
    [
        (b"", 6, 2, False, ValueError),
        (bytes([1, 2]), 6, 2, False, ValueError),
        (bytes(4099), 6, 2, False, ValueError),
        (bytes([1, 2, 6]), 6, 2, False, ValueError),
        (bytes([1, 2, 3]), 6, 4, False, ValueError),
        (bytes([1, 2, 3]), True, 2, False, TypeError),
        (bytes([1, 2, 3]), 6, 2, 1, TypeError),
    ],
)
def test_open_pair_refuses_invalid_windows(
    source: bytes, base: int, multiplier: int, emit: bool, error: type[Exception]
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reflected_multiply")
    with pytest.raises(error):
        native.open_even_h_pair(source, base, multiplier, emit)


def _periodic_cli_trace(
    python: str, fixture: Path, cwd: Path, args: tuple[str, ...], expected: int
) -> tuple[dict[str, object], dict[str, int]]:
    traced = subprocess.run(
        fixture_command(
            python, fixture, "certified-window", "--track-periodic-radix", *args
        ),
        cwd=cwd,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert traced.returncode == expected, traced.stderr
    (work,) = (
        json.loads(line.removeprefix("RADIX_WORK "))
        for line in traced.stderr.splitlines()
        if line.startswith("RADIX_WORK ")
    )
    return json.loads(traced.stdout), work


_PERIODIC_CASES = (
    ("2rev6", 6, 2, (4, 3, 1, 2), -1),
    ("3rev6", 6, 3, (2, 1, 3, 4), -2),
    ("2rev14", 14, 2, (9, 4, 0), -3),
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    ("family", "radix", "multiplier", "motif", "changed"),
    _PERIODIC_CASES,
)
def test_installed_cli_periodic_h_source_and_refusal(
    mode: Literal["native", "pure"],
    family: str,
    radix: int,
    multiplier: int,
    motif: tuple[int, ...],
    changed: int,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    python = installed_interpreter(mode)
    flag = "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW"
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    for damaged in (False, True):
        digits = list(motif * (12 // len(motif)))
        if damaged:
            digits[changed] += 1
        encoded = _encode(bytes(digits), radix)
        radicand = encoded * encoded + 1
        row = list(_literal(bytes(24) + bytes(digits), radix, multiplier, 3))
        args = (
            family,
            "--seed",
            f"sqrt({radicand})",
            "--nth",
            "6",
            "--spatial-band-start=-32",
            "--spatial-band-count=30",
            "--max-radix-work=20000",
            "--format",
            "json",
        )
        for enabled in (False, True):
            monkeypatch.setenv(flag, str(int(enabled)))
            public = run_installed_console(python, tmp_path, *args)
            band = json.loads(public.stdout)["info"]["spatial.digit-band"]
            assert band["start"] == -32 and band["digits"] == row
            answer, work = _periodic_cli_trace(python, fixture, tmp_path, args, 0)
            assert answer == json.loads(public.stdout)
            assert work["periodic_entries"] == int(mode == "native" and enabled)
            assert work["entries"] == work["periodic_entries"]
            assert work["accepted"] == work["periodic_entries"]
        monkeypatch.setenv(flag, "1")
        unfunded = tuple(
            "--max-radix-work=1" if item == "--max-radix-work=20000" else item
            for item in args
        )
        refusal = run_installed_console(python, tmp_path, *unfunded, expected=2)
        assert json.loads(refusal.stdout)["status"] == "budget_exhausted"
        _, work = _periodic_cli_trace(python, fixture, tmp_path, unfunded, 2)
        assert work["periodic_entries"] == 0 and work["entries"] == 0


@pytest.mark.parametrize(
    ("radix", "multiplier", "source"),
    (
        (6, 2, bytes((4, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1))),
        (6, 3, bytes((2, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 2))),
        (14, 2, bytes((9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1))),
    ),
)
def test_stationary_finite_source_has_no_period_assumption(
    radix: int, multiplier: int, source: bytes
) -> None:
    assert all(source[period:] != source[:-period] for period in (2, 3, 4))
    for pairs in range(2, len(source)):
        period_result, scans, period_checks = periodic_h_response.periodic_response(
            source, 24, pairs, radix, multiplier
        )
        assert period_result is None and scans == 27 and period_checks == 0
        result, cells = periodic_h_response.stationary_response(
            source, 24, pairs, radix, multiplier
        )
        literal = _literal(bytes(24) + source, radix, multiplier, pairs)
        assert result == literal == bytes(24 - pairs) + source[:-pairs]
        assert cells == len(source)
    changed = bytes((source[0] + 1,)) + source[1:]
    assert periodic_h_response.stationary_response(
        changed, 24, 3, radix, multiplier
    ) == (
        None,
        len(source),
    )
    assert periodic_h_response.stationary_response(source, 3, 3, radix, multiplier) == (
        None,
        0,
    )


@pytest.mark.requires_native
@pytest.mark.parametrize(
    ("radix", "multiplier", "source"),
    (
        (6, 2, bytes((4, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1))),
        (6, 3, bytes((2, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 2))),
        (14, 2, bytes((9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1))),
    ),
)
def test_native_stationary_source_and_refusal(
    radix: int, multiplier: int, source: bytes
) -> None:
    module = kernels.reflected_multiply_module()
    assert module is not None
    action = getattr(module, "checked_radix_window", None)
    periodic = getattr(module, "checked_periodic_radix_window", None)
    assert callable(action) and callable(periodic)
    for changed in (False, True):
        digits = bytes((source[0] + int(changed),)) + source[1:]
        encoded = _encode(bytes(digits), radix)
        raw: object = periodic(encoded, radix, multiplier, 36, 6, True)
        assert type(raw) is tuple
        packet = cast(tuple[object, ...], raw)
        assert packet[8:13] == ((27, 12, 0, 0, 0) if changed else (27, 12, 6, 1, 6))
        assert packet[5] == (48 if changed else 12)
        checked = open_h_pair.checked_radix_window(
            encoded,
            radix,
            multiplier,
            36,
            action,
            6,
            reserve_certificate=lambda _: True,
        )
        assert checked == tuple(cast(bytes, packet[2]))
        if not changed:
            forged = list(packet)
            forged[9] = 0
            check = private_test_attribute(open_h_pair, "_check_window")
            assert callable(check)
            with pytest.raises(ValueError, match="periodic H accounting"):
                check(
                    encoded,
                    radix,
                    multiplier,
                    36,
                    tuple(forged),
                    0 if sys.version_info >= (3, 13) else 2,
                    6,
                    prepaid_period=True,
                )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    ("family", "radix", "multiplier", "source"),
    (
        ("2rev6", 6, 2, (4, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1)),
        ("3rev6", 6, 3, (2, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 2)),
        ("2rev14", 14, 2, (9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1)),
    ),
)
def test_installed_stationary_h_query_and_refusal(
    mode: Literal["native", "pure"],
    family: str,
    radix: int,
    multiplier: int,
    source: tuple[int, ...],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    python = installed_interpreter(mode)
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    flag = "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW"
    for changed in (False, True):
        digits = (source[0] + int(changed), *source[1:])
        encoded = _encode(bytes(digits), radix)
        row = list(_literal(bytes(24) + bytes(digits), radix, multiplier, 6))
        args = (
            family,
            "--seed",
            f"sqrt({encoded * encoded + 1})",
            "--nth",
            "12",
            "--spatial-band-start=-29",
            "--spatial-band-count=24",
            "--max-radix-work=20000",
            "--format",
            "json",
        )
        monkeypatch.setenv(flag, "0")
        off = run_installed_console(python, tmp_path, *args)
        expected = json.loads(off.stdout)["info"]["spatial.digit-band"]
        assert expected["start"] == -29 and expected["digits"] == row
        monkeypatch.setenv(flag, "1")
        on = run_installed_console(python, tmp_path, *args)
        assert json.loads(on.stdout)["info"]["spatial.digit-band"] == expected
        answer, work = _periodic_cli_trace(python, fixture, tmp_path, args, 0)
        assert answer == json.loads(on.stdout)
        assert work["periodic_entries"] == int(mode == "native")
        assert work["entries"] == work["periodic_entries"]
        assert work["accepted"] == work["periodic_entries"]


@pytest.mark.requires_native
@pytest.mark.parametrize(
    ("radix", "multiplier", "motif"),
    [(r, m, motif) for _, r, m, motif, _ in _PERIODIC_CASES],
)
def test_native_h_bounded_ordered_fringe_controls(
    radix: int, multiplier: int, motif: tuple[int, ...]
) -> None:
    module = kernels.reflected_multiply_module()
    assert module is not None
    periodic = getattr(module, "checked_periodic_radix_window", None)
    direct = getattr(module, "checked_radix_window", None)
    assert callable(periodic) and callable(direct)
    tail = bytes(motif * 3)
    for prefix, boundary, pairs, compact in product(
        (0, 1, 3, 6), (0, radix // multiplier, radix - 1), (1, 2, 3), (False, True)
    ):
        source = bytes(prefix) + bytes((boundary,)) + tail
        encoded = _encode(source, radix)
        expected = _literal(source, radix, multiplier, pairs)
        proposal = cast(
            tuple[object, ...],
            periodic(encoded, radix, multiplier, len(source), pairs, compact),
        )
        ordinary = cast(
            tuple[object, ...],
            direct(encoded, radix, multiplier, len(source), pairs, compact),
        )
        assert proposal[0] == ordinary[0] == source
        assert proposal[2] == ordinary[2] == expected
        assert len(expected) == len(source) - 2 * pairs
        skipped, compositions, cropped = proposal[10:13]
        if skipped:
            assert compact and pairs >= 2
            assert (skipped, compositions, cropped) == (pairs, 1, pairs)
        else:
            assert (compositions, cropped) == (0, 0)
        zero_prefix = len(source) - len(source.lstrip(b"\0"))
        if not compact or pairs < 2 or zero_prefix <= pairs:
            assert (skipped, compositions, cropped) == (0, 0, 0)

    # Same width, aligned motif and all other cells; changing its actual left
    # predecessor changes the first motif cell's response. The predecessor is
    # part of the source authority and cannot be inferred from motif/phase.
    source_zero = bytes(4) + tail
    source_marked = bytes(3) + bytes((radix // multiplier,)) + tail
    assert (
        _literal(source_zero, radix, multiplier, 1)[3]
        != _literal(source_marked, radix, multiplier, 1)[3]
    )
    for source in (source_zero, source_marked):
        packet = cast(
            tuple[object, ...],
            periodic(_encode(source, radix), radix, multiplier, len(source), 1, True),
        )
        assert packet[2] == _literal(source, radix, multiplier, 1)


@pytest.mark.requires_native
@pytest.mark.parametrize(
    "action_name", ("checked_radix_window", "checked_periodic_radix_window")
)
def test_native_h_keeps_divisor_guard(action_name: str) -> None:
    module = kernels.reflected_multiply_module()
    assert module is not None
    action = getattr(module, action_name)
    with pytest.raises(ValueError, match="geometry"):
        action(1, 6, 4, 8, 2, True)
