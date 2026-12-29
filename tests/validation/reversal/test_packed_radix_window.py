"""Independent lane arithmetic checks the ordered radix action."""

import builtins
import json
import subprocess
import sys
from collections.abc import Callable
from fractions import Fraction
from itertools import product
from pathlib import Path
from types import SimpleNamespace
from typing import Literal, cast

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.arithmetic.carry.ordered_radix_response import (
    OrderedRadixResponse,
    packed_radix_work,
)
from number_compiler.arithmetic.fields.certified_real import (
    EOffset,
    certified_scaled_floor,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import (
    open_h_pair,
    packed_radix_window,
    radix_window,
)
from tests.support.installed_wheel_fixture import (
    find_installed_interpreter,
    fixture_command,
)
from tests.validation.reversal.test_certified_radix_window import install_window_probe


@pytest.mark.parametrize(
    "radix,multiplier", ((6, 2), (6, 3), (10, 2), (10, 5), (14, 2))
)
def test_packed_local_law_all_ordered_triples(radix: int, multiplier: int) -> None:
    owner = OrderedRadixResponse(radix, multiplier)
    for triple in product(range(radix), repeat=3):
        digits = bytes(triple)
        assert packed_radix_window.packed_radix_window(
            digits, radix, multiplier, 1
        ) == owner.open_window(digits)


@pytest.mark.parametrize("radix,multiplier", ((6, 2), (6, 3), (10, 5), (14, 2)))
@pytest.mark.parametrize("pairs", (2, 12, 32))
def test_packed_temporal_rows_keep_both_cropped_faces(
    radix: int, multiplier: int, pairs: int
) -> None:
    digits = bytes((index * 7 + 3) % radix for index in range(104))
    owner = OrderedRadixResponse(radix, multiplier)
    expected = bytearray(digits)
    for _ in range(pairs):
        expected = owner.open_window(expected)
    assert (
        packed_radix_window.packed_radix_window(digits, radix, multiplier, pairs)
        == expected
    )


def test_packed_work_preflight_and_scalar_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = EOffset(120)
    kwargs = dict(max_steps=64, max_state_bits=4096, radix=6, multiplier=2)
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(
        source, 64, -42, 40, max_work=1_000_000, **kwargs
    )
    short = radix_window.root_even_band(source, 4, 0, 6, max_work=1_000_000, **kwargs)
    native_calls = install_window_probe(monkeypatch)
    calls: list[int] = []
    incumbent = packed_radix_window.packed_radix_window

    def tracked(digits: bytes, radix: int, multiplier: int, pairs: int) -> bytes:
        calls.append(pairs)
        return incumbent(digits, radix, multiplier, pairs)

    monkeypatch.setattr(packed_radix_window, "packed_radix_window", tracked)
    assert (
        radix_window.root_even_band(source, 4, 0, 6, max_work=1_000_000, **kwargs)
        == short
    )
    assert len(native_calls) == 1 and calls == []
    assert (
        radix_window.root_even_band(source, 64, -42, 40, max_work=500_000, **kwargs)
        == expected
    )
    assert len(native_calls) == 2 and calls == []
    # 2,376 baseline + 2×3,504 source + 18,688 native + 78,651
    # issuer allowance + 795,520 packed work gives this exact boundary.
    assert (
        radix_window.root_even_band(source, 64, -42, 40, max_work=902_242, **kwargs)
        == expected
    )
    assert len(native_calls) == 3 and calls == []
    assert (
        radix_window.root_even_band(source, 64, -42, 40, max_work=902_243, **kwargs)
        == expected
    )
    assert len(native_calls) == 4 and calls == [32]
    calls.clear()
    assert (
        radix_window.root_even_band(source, 64, -42, 40, max_work=1_000_000, **kwargs)
        == expected
    )
    assert len(native_calls) == 5 and calls == [32]


@pytest.mark.parametrize(
    "radix,multiplier,motif",
    ((6, 2, (4, 3, 1, 2)), (6, 3, (2, 1, 3, 4)), (14, 2, (9, 4, 0))),
)
def test_unfunded_packed_checker_does_not_import_its_runtime(
    radix: int, multiplier: int, motif: tuple[int, ...], monkeypatch: pytest.MonkeyPatch
) -> None:
    encoded = 0
    for digit in motif * (12 // len(motif)):
        encoded = encoded * radix + digit
    source = Fraction(encoded * encoded + 1)
    kwargs = dict(
        max_steps=6,
        max_state_bits=4096,
        max_work=20_000,
        radix=radix,
        multiplier=multiplier,
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(source, 6, -32, 30, **kwargs)
    native_calls = install_window_probe(monkeypatch)
    imported: list[str] = []
    original_import = builtins.__import__

    def tracked_import(
        name: str,
        globals: dict[str, object] | None = None,
        locals: dict[str, object] | None = None,
        fromlist: tuple[str, ...] = (),
        level: int = 0,
    ) -> object:
        if name.endswith(".packed_radix_window"):
            imported.append(name)
        return original_import(name, globals, locals, fromlist, level)

    monkeypatch.setattr(builtins, "__import__", tracked_import)
    assert radix_window.root_even_band(source, 6, -32, 30, **kwargs) == expected
    assert len(native_calls) == 1
    assert packed_radix_work(36, 3, multiplier) > 20_000
    assert packed_radix_window.packed_radix_work is packed_radix_work
    assert imported == []


def test_one_decimal_pair_retains_the_scalar_checker(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = EOffset(120)
    limits = dict(
        max_steps=2, max_state_bits=4096, max_work=1_000_000, radix=10, multiplier=2
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(source, 2, 0, 16, **limits)
    calls = install_window_probe(monkeypatch)
    assert radix_window.root_even_band(source, 2, 0, 16, **limits) == expected
    assert len(calls) == 1


def test_packed_scratch_cap_keeps_scalar_check(monkeypatch: pytest.MonkeyPatch) -> None:
    source = EOffset(120)
    kwargs = dict(
        max_steps=64, max_state_bits=500, max_work=1_000_000, radix=6, multiplier=2
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(source, 64, -42, 40, **kwargs)
    native_calls = install_window_probe(monkeypatch)

    def forbidden(*args: object) -> bytes:
        raise AssertionError("packed scratch was not funded")

    monkeypatch.setattr(packed_radix_window, "packed_radix_window", forbidden)
    assert radix_window.root_even_band(source, 64, -42, 40, **kwargs) == expected
    assert len(native_calls) == 1


def test_e_work_refusal_precedes_native_source(monkeypatch: pytest.MonkeyPatch) -> None:
    def forbidden() -> None:
        raise AssertionError("native issuer entered before the work refusal")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    monkeypatch.setattr(open_h_pair, "reflected_multiply_module", forbidden)
    with pytest.raises(BudgetExhausted, match="radix work limit"):
        radix_window.root_even_band(
            EOffset(120),
            64,
            -42,
            40,
            max_steps=64,
            max_state_bits=4096,
            max_work=1,
            radix=14,
            multiplier=2,
        )


def test_packed_rejects_invalid_geometry_and_digit() -> None:
    with pytest.raises(ValueError, match="packed radix"):
        packed_radix_window.packed_radix_window(b"\x00\x06\x00", 6, 2, 1)
    with pytest.raises(ValueError, match="packed radix"):
        packed_radix_window.packed_radix_window(b"\x00\x00", 6, 2, 1)


def test_packed_checker_rejects_changed_native_output(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    install_window_probe(monkeypatch)
    module = cast(SimpleNamespace, vars(open_h_pair)["reflected_multiply_module"]())
    original = cast(Callable[..., tuple[object, ...]], module.checked_radix_window)

    def changed(*args: int) -> tuple[object, ...]:
        fields = list(original(*args))
        output = fields[2]
        assert isinstance(output, bytes)
        altered = bytearray(output)
        altered[0] = (altered[0] + 1) % 6
        fields[2] = bytes(altered)
        return tuple(fields)

    with pytest.raises(ValueError, match="action mismatch"):
        open_h_pair.checked_radix_window(12345, 6, 2, 10, changed, 2, packed_check=True)


@pytest.mark.parametrize("tamper", ("cost", "chunks", "operations"))
def test_e_issuer_rejects_tampered_work(
    tamper: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    charges: list[int] = []
    encoded = certified_scaled_floor(EOffset(120), 7, 4096, charges.append, radix=14)
    install_window_probe(monkeypatch)
    module = cast(SimpleNamespace, vars(open_h_pair)["reflected_multiply_module"]())
    original = cast(Callable[..., tuple[object, ...]], module.checked_radix_window)

    def changed(*args: int) -> tuple[object, ...]:
        fields = list(original(encoded, 14, 2, 10, 2))
        fields[6] = 0 if sys.version_info >= (3, 13) else 1
        return (
            *fields,
            sum(charges) + int(tamper == "cost"),
            1,
            6 + int(tamper == "chunks"),
            1,
            2,
            0,
            100_001 if tamper == "operations" else 1,
            0,
        )

    with pytest.raises(ValueError, match="native real"):
        open_h_pair.checked_real_radix_window(
            0, 120, 0, 1, 14, 7, 2, 10, encoded, sum(charges), changed, 2
        )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("seed", ("120+e", "phi"))
@pytest.mark.parametrize("family", ("2rev6", "2rev14"))
@pytest.mark.parametrize("max_work", (500_000, 1_000_000))
def test_installed_packed_window_and_budget_fallback(
    mode: Literal["native", "pure"],
    seed: str,
    family: str,
    max_work: int,
    tmp_path: Path,
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    outputs: list[object] = []
    for enabled in (False, True):
        env = installed_environment()
        env["NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW"] = str(int(enabled))
        env["NUMBER_COMPILER_EXPERIMENTAL_OPEN_H"] = "0"
        result = subprocess.run(
            fixture_command(
                python,
                fixture,
                "certified-window",
                "--track-packed-radix",
                family,
                "--seed",
                seed,
                "--nth",
                "64",
                "--spatial-band-start",
                "-42",
                "--spatial-band-count",
                "40",
                "--max-state-bits",
                "4096",
                "--max-radix-work",
                str(max_work),
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=env,
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        (work,) = (
            json.loads(line.removeprefix("RADIX_WORK "))
            for line in result.stderr.splitlines()
            if line.startswith("RADIX_WORK ")
        )
        active = int(mode == "native" and enabled and sys.byteorder == "little")
        assert work == dict(
            floors=1,
            entries=active,
            pi_entries=0,
            real_entries=active,
            accepted=active,
            local=0,
            packed=int(bool(active) and max_work == 1_000_000),
        )
        outputs.append(json.loads(result.stdout))
    assert outputs[0] == outputs[1]
