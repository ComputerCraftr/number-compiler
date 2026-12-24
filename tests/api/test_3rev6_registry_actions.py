"""Registry integration for the bounded seed-one affine phase action."""

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.even_reverse import core, six_value
from number_compiler.sequences.even_reverse.six_observer import SIX_PHASE_ROWS


def _literal(seed: int, ticks: int) -> int:
    value = seed
    for _ in range(ticks):
        source, reverse = value, 0
        while source:
            source, digit = divmod(source, 6)
            reverse = 6 * reverse + digit
        value = 3 * reverse
    return value


@pytest.mark.parametrize("tick", (12, 24, 1585))
def test_registry_seed_one_has_logarithmic_work(
    tick: int, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    expected = _literal(1, tick)
    calls = {"products": 0, "phase": 0, "squares": 0}
    product = core.bounded_product
    phase = six_value.seed_one_value

    def counted_product(left: int, right: int, addend: int, max_bits: int) -> int:
        calls["products"] += 1
        if left == right and left >= 6**6 and not addend:
            calls["squares"] += 1
        return product(left, right, addend, max_bits)

    def counted_phase(index: int, max_bits: int) -> int:
        calls["phase"] += 1
        return phase(index, max_bits)

    def no_chronology(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("seed-one registry path stepped chronologically")

    monkeypatch.setattr(six_value, "bounded_product", counted_product)
    monkeypatch.setattr(six_value, "seed_one_value", counted_phase)
    monkeypatch.setattr(core, "bounded_step", no_chronology)
    assert (
        main(
            [
                "3rev6",
                "--seed",
                "1",
                "--nth",
                str(tick),
                "--max-steps",
                str(tick),
                "--max-state-bits",
                "8192",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)
    assert result["family"] == "3rev6"
    assert result["index"] == tick
    assert int(result["value"]) == expected
    cycle = (tick - 12) // 12
    assert calls["phase"] == 1
    assert calls["squares"] == max(0, cycle.bit_length() - 1)
    assert 0 < calls["products"] <= 100 + 8 * cycle.bit_length()


@pytest.mark.parametrize("left_count,right_count", ((2, 3), (67, 64)))
def test_phase_actions_compose(
    left_count: int, right_count: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    product = core.bounded_product
    count = 0

    def counted(left: int, right: int, addend: int, max_bits: int) -> int:
        nonlocal count
        count += 1
        return product(left, right, addend, max_bits)

    monkeypatch.setattr(six_value, "bounded_product", counted)
    for block in (SIX_PHASE_ROWS[0][0], SIX_PHASE_ROWS[0][2]):
        count = 0
        total = left_count + right_count
        direct = six_value.repeat_block(1, block, total, 8192)
        direct_count = count
        assert direct == int("1" + block * total, 6)
        assert direct_count <= 20 + 3 * total.bit_length()
        split = six_value.repeat_block(
            six_value.repeat_block(1, block, left_count, 8192),
            block,
            right_count,
            8192,
        )
        assert split == direct


def test_registry_other_seed_keeps_chronological_fallback(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    steps = 0
    step = core.bounded_step

    def counted(value: int, radix: int, multiplier: int, max_bits: int) -> int:
        nonlocal steps
        steps += 1
        return step(value, radix, multiplier, max_bits)

    def no_phase(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("unrelated seed used seed-one action")

    monkeypatch.setattr(core, "bounded_step", counted)
    monkeypatch.setattr(six_value, "seed_one_value", no_phase)
    assert (
        main(
            ["3rev6", "--seed", "2", "--nth", "24", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)
    assert result["family"] == "3rev6"
    assert result["index"] == 24
    assert int(result["value"]) == _literal(2, 24)
    assert steps == 24


def test_registry_first_refusal_and_seed_two_boundary(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    phases = 0
    products = 0
    steps = 0
    phase = six_value.seed_one_value
    product = core.bounded_product
    step = core.bounded_step

    def counted_phase(index: int, max_bits: int) -> int:
        nonlocal phases
        phases += 1
        return phase(index, max_bits)

    def counted_product(left: int, right: int, addend: int, max_bits: int) -> int:
        nonlocal products
        products += 1
        return product(left, right, addend, max_bits)

    def counted_step(value: int, radix: int, multiplier: int, max_bits: int) -> int:
        nonlocal steps
        steps += 1
        return step(value, radix, multiplier, max_bits)

    monkeypatch.setattr(six_value, "seed_one_value", counted_phase)
    monkeypatch.setattr(six_value, "bounded_product", counted_product)
    monkeypatch.setattr(core, "bounded_step", counted_step)
    assert (
        main(
            [
                "3rev6",
                "--seed",
                "1",
                "--nth",
                "1585",
                "--max-steps",
                "1585",
                "--max-state-bits",
                "4095",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 2
    )
    capsys.readouterr()
    assert phases == 1
    assert steps == 0
    assert products <= 100 + 8 * ((1585 - 12) // 12).bit_length()
    for cap, status, expected_steps in ((2, 2, 1), (3, 0, 2)):
        steps = 0
        assert (
            main(
                [
                    "3rev6",
                    "--seed",
                    "2",
                    "--nth",
                    "2",
                    "--max-state-bits",
                    str(cap),
                    "--format",
                    "json",
                ],
                shared_cache=False,
            )
            == status
        )
        captured = capsys.readouterr()
        if status == 0:
            result = json.loads(captured.out)
            assert result["family"] == "3rev6"
            assert result["index"] == 2
            assert int(result["value"]) == 3
        assert steps == expected_steps
        assert phases == 1
