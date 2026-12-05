"""Check the weighted source rows independently of the installed verifier."""

import json
from collections import Counter
from dataclasses import replace
from math import gcd
from pathlib import Path
from typing import TypedDict

import pytest

from number_compiler.sequences.power_numbers import fermat_order_witness as owner
from number_compiler.sequences.power_numbers.certificate import (
    FERMAT_FOUR_JOINT_ROTATION_METHOD,
    FERMAT_SIX_JOINT_CHARACTER_METHOD,
    fermat_depth_certificate,
)
from tests.support.private_attributes import private_test_attribute

_DATA = Path(__file__).parent / "data"


class _WeightedRows(TypedDict):
    index: int
    precision: int
    rotation: int
    ratio_weight: int
    rows: list[tuple[int, list[tuple[int, int]]]]


def _literal_weighted_contraction(
    source: _WeightedRows,
) -> owner.FermatJointCharacterEvidence:
    modulus = (1 << (1 << source["index"])) + 1
    character_modulus = 1 << source["precision"]
    weight = source["ratio_weight"]
    assert weight == character_modulus // 2
    sums: Counter[int] = Counter({2: source["rotation"], 3: 2 * weight, 5: -weight})
    sign = 1
    for coefficient, row in source["rows"]:
        assert 0 < coefficient < character_modulus
        left, right = 1, 1
        for base, exponent in row:
            assert gcd(base, modulus) == 1
            if exponent > 0:
                left = left * base**exponent % modulus
            else:
                right = right * base**-exponent % modulus
            sums[base] += coefficient * exponent
        if left == (-right) % modulus:
            sign *= (-1) ** coefficient
        else:
            assert left == right, "invalid multiplicative row"
    root = 1
    for base, exponent in sums.items():
        quotient, remainder = divmod(exponent, character_modulus)
        assert remainder == 0, "weighted coordinates did not cancel"
        root = root * pow(base, quotient, modulus) % modulus
    return owner.FermatJointCharacterEvidence(
        source["index"],
        source["precision"],
        9,
        5,
        root,
        source["rotation"],
        sign,
        weight,
    )


@pytest.mark.parametrize(
    "expected", [owner.F5_JOINT_CHARACTER, owner.F6_JOINT_CHARACTER]
)
def test_signed_rows_contract_to_the_live_character_receipt(
    expected: owner.FermatJointCharacterEvidence,
) -> None:
    path = _DATA / f"fermat_{expected.index}_joint_character.json"
    source: _WeightedRows = json.loads(path.read_text())
    receipt = _literal_weighted_contraction(source)
    assert receipt == expected
    assert owner.check_fermat_joint_character(receipt.index, receipt) == (
        True,
        2 * receipt.precision - 1,
    )

    weight, row = source["rows"][0]
    invalid = [*row, (7, 1)]
    changed = [*source["rows"]]
    changed[0] = (weight, invalid)
    with pytest.raises(AssertionError, match="invalid multiplicative row"):
        _literal_weighted_contraction({**source, "rows": changed})
    changed[0] = (weight - 1, row)
    with pytest.raises(AssertionError, match="weighted coordinates"):
        _literal_weighted_contraction({**source, "rows": changed})


def test_foreign_and_mutated_character_receipts_are_rejected() -> None:
    receipt = owner.F6_JOINT_CHARACTER
    for changed in (
        owner.F5_JOINT_CHARACTER,
        replace(receipt, numerator=5, denominator=9),
        replace(receipt, denominator=0),
        replace(receipt, precision=8),
        replace(receipt, root=receipt.root - 1),
        replace(receipt, root=274177),  # proper factor, hence not a unit
        replace(receipt, ratio_weight=receipt.ratio_weight - 1),
        replace(receipt, rotation=receipt.rotation + 1),
        replace(receipt, sign=-1),
    ):
        assert not owner.check_fermat_joint_character(6, changed)[0]


def test_live_f6_verifies_a_projected_root_without_terminal_or_order_work(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    modular_power = private_test_attribute(owner, "_pow_mod")
    assert callable(modular_power)
    exponents: list[int] = []

    def observe(base: int, exponent: int, modulus: int) -> tuple[int, int]:
        exponents.append(exponent)
        result: object = modular_power(base, exponent, modulus)
        assert isinstance(result, tuple)
        items: tuple[object, ...] = result
        assert len(items) == 2
        value, work = items
        assert isinstance(value, int) and isinstance(work, int)
        return value, work

    monkeypatch.setattr(owner, "_pow_mod", observe)
    certificate = fermat_depth_certificate(6)
    assert (certificate.status, certificate.method) == (
        "composite",
        FERMAT_SIX_JOINT_CHARACTER_METHOD,
    )
    assert certificate.specialization_raw_squarings == 17
    assert exponents == [512, 256]
    assert certificate.factor_witness is None
    assert fermat_depth_certificate(5).factor_witness == 641
    for index in (7, 8):
        assert fermat_depth_certificate(index).status == "unknown"


def test_f4_joint_rotation_checks_the_source_before_transport(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    evidence = owner.F4_JOINT_SIGNED_ROTATION
    assert pow(9 * pow(5, -1, 65537), 1 << 11, 65537) == 8192
    assert owner.check_fermat_four_joint_rotation(evidence) == (True, 11)
    for changed in (
        replace(evidence, phase=12),
        replace(evidence, base=3),
        replace(evidence, anchor_level=10),
    ):
        assert not owner.check_fermat_four_joint_rotation(changed)[0]
    monkeypatch.setattr(
        owner, "F4_BASE_THREE_SIGNED_ROTATION", replace(evidence, base=5)
    )
    alternate = fermat_depth_certificate(4)
    assert (alternate.status, alternate.method) == (
        "prime",
        FERMAT_FOUR_JOINT_ROTATION_METHOD,
    )
    assert alternate.construction_raw_squarings == 11
    assert alternate.specialization_raw_squarings == 0


def test_stable_rule90_g_coefficients_do_not_bind_the_next_wrapped_residue() -> None:
    width = 128
    precision = 5
    coefficient_modulus = 1 << (7 + precision)
    coefficients = [1] + [
        (-1) ** (index // 2) if index % 2 else 0 for index in range(1, width)
    ]
    defects: list[tuple[int, ...]] = []
    for level in range(1, 8):
        squared = [0] * width
        for i, left in enumerate(coefficients):
            for j, right in enumerate(coefficients):
                cut, position = divmod(i + j, width)
                squared[position] += (-1 if cut else 1) * left * right
        coefficients = [value % coefficient_modulus for value in squared]
        if level in (6, 7):
            scaled = [
                divmod(value - (index == 0), 1 << level)
                for index, value in enumerate(coefficients)
            ]
            assert all(remainder == 0 for _, remainder in scaled)
            defects.append(tuple(value % (1 << precision) for value, _ in scaled))
    assert defects[0] == defects[1]

    modulus = (1 << width) + 1
    ratio = 9 * pow(5, -1, modulus) % modulus
    first, second = (pow(ratio, 1 << level, modulus) for level in (6, 7))
    assert first != second
    assert first % 32 == 8 and second % 32 == 14
