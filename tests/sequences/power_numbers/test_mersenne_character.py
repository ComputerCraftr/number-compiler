"""Norm-one certificate admission and observable work on its live demand."""

from __future__ import annotations

import json
from collections import Counter
from math import isqrt
from pathlib import Path
from typing import TypedDict

import pytest

from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.sequences.power_numbers import certificate, mersenne_character
from number_compiler.sequences.power_numbers.etale_factor import quadratic_mul_pair
from number_compiler.sequences.power_numbers.projected_character import read_certificate

_Row = list[int | list[list[int]]]


class _Packet(TypedDict):
    family: str
    version: int
    parameter: int
    candidate: int
    precision: int
    rows: list[_Row]


def _released() -> bytes:
    payload = read_certificate(mersenne_character.ASSET, 4096)
    assert payload is not None
    return payload


def test_independent_plain_and_quadratic_witnesses() -> None:
    plain = Path(__file__).with_name("data") / "mersenne_eleven_character_plain.json"
    plain_work = mersenne_character.check_mersenne_character(11, plain.read_bytes())
    production_work = mersenne_character.check_mersenne_character(11, _released())
    assert plain_work is not None and production_work is not None
    assert plain_work.multiplicative_rows == 36
    assert plain_work.jacobi_checks == 1  # the source, with no extra norm-parity rows
    assert production_work.multiplicative_rows == 28
    assert production_work.jacobi_checks == 3
    assert production_work.payload_bytes < plain_work.payload_bytes
    assert production_work.quadratic_products < plain_work.quadratic_products
    assert production_work.norm_checks < plain_work.norm_checks


def test_released_rows_contract_to_the_kernel_relation() -> None:
    packet: _Packet = json.loads(_released())
    projected: Counter[tuple[int, int]] = Counter()
    for row in packet["rows"]:
        weight, terms = row[0], row[4]
        assert isinstance(weight, int) and isinstance(terms, list)
        for a, b, exponent in terms:
            projected[(a, b)] += weight * exponent

    modulus = packet["candidate"]
    root = (1, 0)
    for (a, b), total in projected.items():
        quotient, remainder = divmod(total, 4)
        assert remainder == 0
        inverse = pow(a * a - 3 * b * b, -1, modulus)
        real = (a * a + 3 * b * b) * inverse % modulus
        imaginary = 2 * a * b * inverse % modulus
        base = (real, imaginary if quotient > 0 else -imaginary % modulus)
        for _ in range(abs(quotient)):
            root = quadratic_mul_pair(root, base, 3, modulus)
    assert root == (853, 277)


def test_foreign_candidate_family_and_mutated_certificate() -> None:
    payload = _released()
    for exponent in (7, 13, 23, 10, True):
        assert mersenne_character.check_mersenne_character(exponent, payload) is None
    original: _Packet = json.loads(payload)
    mutations: tuple[dict[str, object], ...] = (
        {"candidate": 8191},
        {"parameter": 13},
        {"family": "fermat"},
        {"precision": 1},
        {"precision": 11},
        {"precision": True},
        {"version": True},
        {"rows": []},
    )
    for mutation in mutations:
        changed = json.dumps({**original, **mutation}).encode()
        assert mersenne_character.check_mersenne_character(11, changed) is None
    assert mersenne_character.check_mersenne_character(11, payload + b"\0") is None
    assert mersenne_character.check_mersenne_character(11, b"[" * 4097) is None
    duplicate = payload.replace(
        b'"candidate":2047', b'"candidate":127,"candidate":2047'
    )
    assert mersenne_character.check_mersenne_character(11, duplicate) is None


def test_altered_source_norm_sign_orientation_and_weight() -> None:
    original: _Packet = json.loads(_released())
    initial = original["rows"][0]
    terms = initial[4]
    assert isinstance(terms, list)
    sign = initial[3]
    assert isinstance(sign, int)
    a, b, exponent = terms[-1]
    mutations: list[_Row] = [
        [2, *initial[1:]],  # the product stays true, but the weights no longer cancel
        [*initial[:3], -sign, terms],
        [*initial[:4], [*terms[:-1], [a, b, -exponent]]],
        [*initial[:4], [*terms[:-1], [a + 1, b, exponent]]],
    ]
    # Find a nonunit of the candidate in the declared source-pair box.
    nonunit = next(
        [x, y, exponent]
        for x in range(1, 12)
        for y in range(1, 12)
        if (x * x - 3 * y * y) % 23 == 0
    )
    mutations.append([*initial[:4], [*terms[:-1], nonunit]])
    for row in mutations:
        changed = json.dumps(
            {**original, "rows": [row, *original["rows"][1:]]}
        ).encode()
        assert mersenne_character.check_mersenne_character(11, changed) is None
    jacobi_row = next(i for i, row in enumerate(original["rows"]) if row[1] == 2)
    changed_rows = list(original["rows"])
    row = list(changed_rows[jacobi_row])
    row[2] = 0
    changed_rows[jacobi_row] = row
    assert (
        mersenne_character.check_mersenne_character(
            11, json.dumps({**original, "rows": changed_rows}).encode()
        )
        is None
    )


def test_installed_method_admission_precedes_the_generic_threshold(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbid_threshold(*args: object, **kwargs: object) -> None:
        raise AssertionError("the admitted M11 proof entered the terminal threshold")

    monkeypatch.setattr(certificate, "terminal_threshold_probe", forbid_threshold)
    compiler = CanonicalSequenceCompiler()
    result = compiler.resolve_special_theorem("mersenne", 11)
    assert result.primality is not None
    assert result.primality.method == certificate.MERSENNE_ELEVEN_CHARACTER_METHOD
    assert result.primality.status == "composite"
    assert result.primality.specialization_raw_squarings is None
    assert result.factor_witness is None and result.etale_ring_multiplications is None
    work = result.primality.character_replay
    assert work is not None
    assert (work.norm_checks, work.quadratic_products, work.weighted_rows) == (
        32,
        53,
        31,
    )

    def forbid_read(*args: object) -> None:
        raise AssertionError("cached result reread the prepared rows")

    monkeypatch.setattr(mersenne_character, "read_certificate", forbid_read)
    assert compiler.resolve_special_theorem("mersenne", 11) is result
    bounded_factor = compiler.resolve_special_theorem(
        "mersenne", 11, collect_etale_factor=True, max_factor_products=0
    )
    assert bounded_factor.primality is result.primality
    assert bounded_factor.factor_witness is None
    assert bounded_factor.factor_query_status == "product-budget-exceeded"
    with pytest.raises(ValueError, match="max_candidate_bits"):
        certificate.mersenne_depth_certificate(11, max_candidate_bits=10)


def test_release_asset_mutation_and_unavailable_receipt_decline(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    payload = _released()
    for data in (payload + b" ", None):
        with monkeypatch.context() as patch:

            def read_corrupt(
                *_args: object, value: bytes | None = data
            ) -> bytes | None:
                return value

            patch.setattr(mersenne_character, "read_certificate", read_corrupt)
            assert mersenne_character.issued_mersenne_character(11) is None
            result = certificate.mersenne_depth_certificate(11)
            assert result.status == "unknown"
            assert result.factor_witness is None and result.character_replay is None


def test_prime_controls_and_unclosed_projection_keep_separate_semantics() -> None:
    for exponent in (7, 13):
        candidate = (1 << exponent) - 1
        assert all(candidate % d for d in range(2, isqrt(candidate) + 1))
        assert mersenne_character.issued_mersenne_character(exponent) is None
    assert certificate.mersenne_depth_certificate(7).status == "prime"
    assert mersenne_character.issued_mersenne_character(23) is None
