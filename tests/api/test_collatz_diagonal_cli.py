"""The diagonal consumer shares the issued run and distinguishes its clocks."""

import json
from collections.abc import Callable

import pytest

from number_compiler.api.cli import main
from number_compiler.arithmetic.fields.dyadic_unit_phase import DyadicUnitPhase
from tests.support.cold_import import assert_import_stays_lazy


def test_collatz_metadata_keeps_diagonal_projection_lazy() -> None:
    assert_import_stays_lazy(
        "number_compiler.api.family_registry",
        "number_compiler.sequences.collatz.carry_boundary.diagonal_carry_action",
    )


@pytest.mark.parametrize("ticks", [0, 1, 2, 17, 64])
def test_diagonal_cli_preserves_physical_endpoint_and_half_step(
    ticks: int, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main(
            [
                "collatz",
                "--seed",
                "27",
                "--nth",
                str(ticks),
                "--no-value",
                "--info",
                "temporal.diagonal-carry",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.diagonal-carry"]
    expected = 27
    for _ in range(ticks):
        expected = 3 * expected + 1 if expected & 1 else expected // 2
    assert packet["physical_endpoint"] == expected
    assert packet["physical_ticks"] == ticks
    assert packet["all_time_claim"] is False
    normalized = packet["normalized_endpoint"]
    assert expected == (3 * normalized + 1 if packet["phase"] else normalized)
    assert (
        sum(bit << position for position, bit in enumerate(packet["field"]["digits"]))
        == normalized
    )
    assert packet["complete"] is True
    assert packet["weighted_laurent_complete"] is True
    source = 27
    gain, offset = 1, 0
    for step in range(packet["normalized_steps"]):
        if source & 1:
            gain *= 3
            offset = 3 * offset + (1 << step)
            source = 3 * source + 1
        source >>= 1
    assert packet["macro_affine_carries_lsb"] == [
        (gain * (27 % 2**cut) + offset % 2**cut) // 2**cut
        for cut in range(1, packet["field_width"] + 1)
    ]


def test_diagonal_cli_reports_bounded_prefix_as_incomplete(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                "collatz",
                "--seed",
                "27",
                "--nth",
                "17",
                "--no-value",
                "--info",
                "temporal.diagonal-carry",
                "--temporal-clock-max-digits",
                "2",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.diagonal-carry"]
    assert packet["field_width"] == 2
    assert packet["complete"] is False
    assert packet["weighted_laurent_complete"] is False
    assert packet["weighted_laurent_aggregate"] is None


def test_diagonal_cli_reuses_issued_endpoint(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.sequences.collatz.carry_boundary.diagonal_carry_action import (
        CollatzDiagonalField,
        CollatzDiagonalSeam,
    )

    observed: list[int] = []
    reservations: list[int] = []
    original = CollatzDiagonalSeam.field

    def checked(
        seam: CollatzDiagonalSeam,
        bits: int,
        *,
        reserve_bits: Callable[[int], None],
        max_width: int,
    ) -> CollatzDiagonalField:
        observed.append(bits)

        def capture(amount: int) -> None:
            reservations.append(amount)
            reserve_bits(amount)

        return original(seam, bits, reserve_bits=capture, max_width=max_width)

    monkeypatch.setattr(CollatzDiagonalSeam, "field", checked)

    def forbidden_phase(*args: object, **kwargs: object) -> None:
        pytest.fail("the diagonal receiver rebuilt a phase from its sealed gain")

    monkeypatch.setattr(DyadicUnitPhase, "from_exponent", forbidden_phase)
    assert (
        main(
            [
                "collatz",
                "--seed",
                "1486",
                "--nth",
                "24",
                "--no-value",
                "--info",
                "temporal.diagonal-carry",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.diagonal-carry"]
    expected = 1486
    for _ in range(24):
        expected = 3 * expected + 1 if expected & 1 else expected // 2
    assert packet["physical_endpoint"] == expected == 5366
    assert packet["physical_ticks"] == 24
    assert observed
    assert reservations == [8 * (66 * width + 96) for width in observed]
