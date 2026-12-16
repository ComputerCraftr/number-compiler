"""Literal physical controls for folded Q19 deep tile dispatch."""

from __future__ import annotations

from collections.abc import Iterable
from itertools import pairwise

import pytest

pytestmark = pytest.mark.validation


def _fold(digits: list[int]) -> tuple[bytes, int]:
    """Form the ordered outer-to-inner pair field from units-first digits."""
    size = len(digits)
    half = bytes(digits[size - 1 - i] + digits[i] for i in range(size // 2))
    center = digits[size // 2] if size % 2 else -1
    return half, center


def _source(text: str) -> list[int]:
    assert text[0] != "0"
    return [int(ch) for ch in text[::-1]]


def _normalize(pair_sums: Iterable[int]) -> list[int]:
    """Keep the next carry in the spare leading digit of a literal decimal row."""
    row = [0]
    for total in pair_sums:
        carry, row[-1] = divmod(total + row[-1], 10)
        row.append(carry)
    if row[-1] == 0:
        row.pop()
    return row


def _evolve(digits: list[int], ticks: int) -> tuple[tuple[bytes, int], int, int]:
    visits = births = 0
    for _ in range(ticks):
        visits += len(digits)
        row = _normalize(map(int.__add__, digits, reversed(digits)))
        births += len(row) - len(digits)
        digits = row
    return _fold(digits), visits, births


def _wide_sources() -> tuple[str, ...]:
    # The first pair shares its first 32 outer pairs while the body differs.
    head, tail = "19" * 40, "91" * 40
    body = "1234567890" * 112
    changed = body[:500] + "8765432109" + body[510:]
    return (
        head + body + tail,
        head + changed + tail,
        "1" + "12" * 639 + "9",
        "9" + "87" * 639 + "1",
        "1" + "9" * 1100 + "2",
        "1" + "0" * 550 + "9" * 170 + "0" * 550 + "1",
    )


def test_repeated_probe_head_hides_a_distinct_interior() -> None:
    first, second, *_ = _wide_sources()
    a, b = _fold(_source(first))[0], _fold(_source(second))[0]
    assert a[:32] == b[:32]
    assert a != b
    assert all(0 <= x <= 18 for x in a + b)
    assert any(a != b for a, b in pairwise((a, b)))


@pytest.mark.parametrize("source", _wide_sources())
@pytest.mark.parametrize("ticks", (8, 15, 16, 17, 24, 31, 32, 33))
def test_deep_tiles_match_literal_width_and_ordered_fields(
    source: str, ticks: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    monkeypatch.delenv("NUMBER_COMPILER_Q19_BORDER_MACRO", raising=False)
    monkeypatch.delenv("NUMBER_COMPILER_Q19_BIRTH_MARKER", raising=False)
    original = _source(source)
    half, center = _fold(original)
    expected, visits, births = _evolve(original, ticks)
    for cap in (300_000, 4 << 20):
        result, middle, receipt = native.add_folded(half, center, ticks, cap)
        assert (result, middle) == expected
        assert receipt[4] == births
        assert native.add_folded_width(half, center, ticks, cap) == (
            *expected,
            visits,
        )


def _carry_tape(digits: list[int]) -> tuple[int, ...]:
    carry = 0
    tape: list[int] = []
    for left, right in zip(digits, reversed(digits), strict=True):
        carry = (left + right + carry) // 10
        tape.append(carry)
    return tuple(tape)


def test_delayed_opposite_seam_distinguishes_two_step_response() -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    source = "19" + "9" * 80 + "0" + "0" * 80
    a = _source(source + "10")
    b = _source(source + "90")
    a1, _, _ = _evolve(a, 1)
    b1, _, _ = _evolve(b, 1)
    a2, _, _ = _evolve(a, 2)
    b2, _, _ = _evolve(b, 2)
    assert _carry_tape(a) == _carry_tape(b)
    assert a1 != b1 and a2 != b2
    assert a2[0][2:32] != b2[0][2:32]
    for src in (a, b):
        half, center = _fold(src)
        for ticks in (1, 2, 16):
            expected, _, _ = _evolve(src, ticks)
            assert native.add_folded(half, center, ticks, 4 << 20)[:2] == expected


def _literal_field(
    half: bytes, center: int, ticks: int
) -> tuple[tuple[bytes, int], int, int]:
    visits = births = 0
    for _ in range(ticks):
        field = half + (bytes((2 * center,)) if center >= 0 else b"") + half[::-1]
        visits += len(field)
        digits = _normalize(field)
        births += len(digits) - len(field)
        half, center = _fold(digits)
    return (half, center), visits, births


@pytest.mark.parametrize("phase", range(15))
@pytest.mark.parametrize("center", (-1, 4))
def test_existing_275_state_rotor_physical_embeddings(
    phase: int, center: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    monkeypatch.delenv("NUMBER_COMPILER_Q19_BORDER_MACRO", raising=False)
    monkeypatch.delenv("NUMBER_COMPILER_Q19_BIRTH_MARKER", raising=False)
    motif = (14, 15, 13, 7, 5, 7, 10, 1)
    half = bytes(motif[(i + phase) % len(motif)] for i in range(512))
    for ticks in (16, 32):
        expected, visits, births = _literal_field(half, center, ticks)
        for cap in (300_000, 600_000, 4 << 20):
            result, middle, receipt = native.add_folded(half, center, ticks, cap)
            assert (result, middle) == expected
            assert receipt[4] == births
            assert native.add_folded_width(half, center, ticks, cap) == (
                *expected,
                visits,
            )


def test_cpp_deep_dispatch_and_exact_capacity(tmp_path: object) -> None:
    from pathlib import Path

    from tests.support.native_cpp import run_cpp_control

    assert isinstance(tmp_path, Path)
    fixture = Path(__file__).with_name("native_q19_deep_dispatch.cpp")
    native = fixture.resolve().parents[3] / "src/number_compiler/kernels/native_reverse"
    output = run_cpp_control(
        fixture,
        tmp_path / fixture.stem,
        includes=(native,),
        linked_sources=(native / "causal_add.cpp", native / "q19_phase_guard.cpp"),
    )
    assert output.startswith("deep16 1 hits ")


@pytest.mark.parametrize("repeated", [True, False])
def test_installed_deep_folded_cli(repeated: bool) -> None:
    import json
    import subprocess

    from devtools.checks.installed_environment import installed_environment
    from tests.support.installed_wheel_fixture import (
        console_command,
        installed_interpreter,
    )
    from tests.support.reference_arithmetic import literal_reverse_add

    # Dyadic cache checkpoints advance the field before native dispatch.
    # A longer uniform source still has a protected repeated interior there.
    motif = (15,) * 1408 if repeated else (14, 15, 13, 7, 5, 7, 10, 1) * 64
    seed = "".join(str(min(9, p)) for p in motif) + "".join(
        str(max(0, p - 9)) for p in reversed(motif)
    )
    command = console_command(
        installed_interpreter("native"),
        "reverse-add",
        "--seed",
        seed,
        "--nth",
        "2048",
        "--info",
        "metrics",
        "--format",
        "json",
    )
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_NATIVE_REVERSE"] = "1"
    result = subprocess.run(
        command, env=env, capture_output=True, text=True, timeout=30, check=True
    )
    packet = json.loads(result.stdout)
    assert packet["value"] == str(literal_reverse_add(int(seed), 2048))
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"][
            "native_reverse_work"
        ]
    )
    assert work["native_pair_tile_eight_actions"] > 0
    if repeated:
        assert work["native_pair_tile_sixteen_actions"] > 0
        assert work["native_pair_tile_sixteen_hits"] > 0
        assert work["native_pair_tile_deep_refusals"] > 0
    else:
        assert not work.get("native_pair_tile_sixteen_actions", 0)
