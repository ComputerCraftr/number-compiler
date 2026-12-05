from __future__ import annotations

import json

import pytest

from number_compiler.api import cli
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.fields.radix import reverse_decimal_and_width
from number_compiler.sequences.double_reverse import dyadic_residue
from number_compiler.sequences.double_reverse.dyadic_residue import (
    seed_one_dyadic_residue,
)
from tests.support.observation_views import information_only_view
from tests.support.private_attributes import private_test_attribute


def _admission_hook() -> object:
    return private_test_attribute(dyadic_residue, "_admit_seed_one")


def _clear_admission() -> None:
    clear = private_test_attribute(_admission_hook(), "cache_clear")
    assert callable(clear)
    clear()


def _admission() -> object:
    hook = _admission_hook()
    assert callable(hook)
    result: object = hook()
    return result


def _admission_cache_size() -> object:
    info = private_test_attribute(_admission_hook(), "cache_info")
    assert callable(info)
    result: object = info()
    return private_test_attribute(result, "currsize")


def _literal(seed: int, count: int) -> list[int]:
    rows = [seed]
    for _ in range(count):
        rows.append(2 * int(str(rows[-1])[::-1]))
    return rows


def test_seed_one_closure_period_and_precision_limit() -> None:
    _clear_admission()
    certificate = _admission()
    assert (
        private_test_attribute(certificate, "states"),
        private_test_attribute(certificate, "edges"),
    ) == (225, 2250)
    rows = _literal(1, 420)
    window = tuple(value % (1 << 18) for value in rows[289:337])
    for divisor in (1, 2, 3, 4, 6, 8, 12, 16, 24):
        assert any(window[i] != window[(i + divisor) % 48] for i in range(48))
    assert all(
        rows[tick] % (1 << 18) == window[(tick - 289) % 48] for tick in range(240, 289)
    )
    for tick in range(290, 421):
        result = seed_one_dyadic_residue(
            1, tick, 18, max_steps=4096, max_state_bits=4096
        )
        assert result is not None
        assert result["residue"] == rows[tick] % (1 << 18) == window[(tick - 289) % 48]
        assert result["correction_actions"] == 4
        assert result["correction_digits"] == 38
    assert [rows[t] % (1 << 19) for t in (240, 288)] == [225440, 487584]
    for seed, bits, steps, state_bits in (
        (168, 18, 4096, 4096),
        (1, 19, 4096, 4096),
        (1, 18, 288, 4096),
        (1, 18, 4096, 479),
    ):
        assert (
            seed_one_dyadic_residue(
                seed, 300, bits, max_steps=steps, max_state_bits=state_bits
            )
            is None
        )


def test_cli_powered_dyadic_readout_does_not_project_a_term(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("powered residue must not evaluate a physical term")

    monkeypatch.setattr(NumberCompiler, "project", forbidden)
    assert (
        cli.main(
            [
                "2rev10",
                "--seed",
                "1",
                "--nth",
                str(10**100 + 23),
                "--no-value",
                "--info",
                "arithmetic.modular",
                "--arithmetic-modular-kind",
                "dyadic",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = information_only_view(
        json.loads(capsys.readouterr().out), "arithmetic.modular", "dyadic"
    )
    assert packet["residue"] == 60412


def test_cli_falls_back_for_an_uncertified_precision(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        cli.main(
            [
                "2rev10",
                "--seed",
                "1",
                "--nth",
                "313",
                "--no-value",
                "--info",
                "arithmetic.modular",
                "--arithmetic-modular-kind",
                "dyadic",
                "--arithmetic-dyadic-bits",
                "19",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = information_only_view(
        json.loads(capsys.readouterr().out), "arithmetic.modular", "dyadic"
    )
    assert packet["modulus"] == 1 << 19
    assert packet["residue"] == _literal(1, 313)[313] % (1 << 19)
    assert "correction_actions" not in packet


def test_mutated_suffix_certificate_refuses_admission(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _clear_admission()
    monkeypatch.setattr(dyadic_residue, "_STATE_COUNTS", (77, 38, 63, 46))
    assert (
        seed_one_dyadic_residue(1, 400, 18, max_steps=4096, max_state_bits=4096) is None
    )


def test_admission_replays_only_the_bounded_source_prefix(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _clear_admission()
    calls = 0

    def counted(value: int) -> tuple[int, int]:
        nonlocal calls
        calls += 1
        return reverse_decimal_and_width(value)

    monkeypatch.setattr(dyadic_residue, "reverse_decimal_and_width", counted)
    assert seed_one_dyadic_residue(1, 290, 18, max_steps=4096, max_state_bits=4096)
    assert calls == 289
    assert seed_one_dyadic_residue(
        1, 10**100 + 23, 18, max_steps=4096, max_state_bits=4096
    )
    assert calls == 289


def test_native_dispatch_preserves_warm_and_unbounded_correction_reads(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _clear_admission()

    def faster(tick: int) -> bool:
        return 512 <= tick <= 1024

    monkeypatch.setattr(dyadic_residue, "_cold_native_endpoint_is_faster", faster)
    options = {"max_steps": 4096, "max_state_bits": 4096}
    assert (
        seed_one_dyadic_residue(
            1, 512, 18, prefer_native_on_cold_request=True, **options
        )
        is None
    )
    assert _admission_cache_size() == 0
    assert seed_one_dyadic_residue(
        1, 10**100 + 23, 18, prefer_native_on_cold_request=True, **options
    )
    assert seed_one_dyadic_residue(
        1, 512, 18, prefer_native_on_cold_request=True, **options
    )
    _clear_admission()
    assert seed_one_dyadic_residue(
        1,
        512,
        18,
        prefer_native_on_cold_request=True,
        max_steps=289,
        max_state_bits=4096,
    )
