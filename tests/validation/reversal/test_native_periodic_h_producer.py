"""A native H period must retain independently checked physical work."""

import sys
from typing import cast

import pytest

from number_compiler import kernels
from number_compiler.sequences.double_reverse import open_h_pair
from tests.support.private_attributes import private_test_attribute
from tests.validation.reversal.installed_native_periodic_h_fixture import (
    encoded_source,
    traced_reads,
)


@pytest.mark.requires_native
def test_native_period_producer_keeps_counters_and_scalar_fallback() -> None:
    module = kernels.reflected_multiply_module()
    assert module is not None
    regular = getattr(module, "checked_radix_window", None)
    periodic = getattr(module, "checked_periodic_radix_window", None)
    assert callable(regular) and callable(periodic)
    encoded = encoded_source()
    old: object = regular(encoded, 14, 2, 40, 6, True)
    proposal: object = periodic(encoded, 14, 2, 40, 6, True)
    assert type(old) is tuple and type(proposal) is tuple
    before = cast(tuple[object, ...], old)
    fields = cast(tuple[object, ...], proposal)
    assert fields[:5] == before[:5] and fields[6] == before[6]
    assert before[5] == 30 and fields[5] == 4
    assert fields[7:] == (31, 8, 4, 6, 1, 6)
    paid: list[int] = []

    def reserve(work: int) -> bool:
        paid.append(work)
        return True

    checked = open_h_pair.checked_radix_window(
        encoded, 14, 2, 40, regular, 6, reserve_certificate=reserve
    )
    assert checked == (0,) * 24 + (9, 4, 9, 4)
    assert paid == [1056]
    fallback: object = periodic(encoded + 1, 14, 2, 40, 6, True)
    assert type(fallback) is tuple
    failure = cast(tuple[object, ...], fallback)
    # E+1 has no period at most four, but its finite ordered cells are stationary.
    assert failure[5] == 10 and failure[7:] == (31, 8 + 7 + 6, 10, 6, 1, 6)
    fallback_output = failure[2]
    assert type(fallback_output) is bytes
    assert open_h_pair.checked_radix_window(
        encoded + 1, 14, 2, 40, regular, 6, reserve_certificate=reserve
    ) == tuple(fallback_output)
    # A periodic word with incorrect ordered cell equations is not a skip.
    wrong: object = periodic(encoded_source(5), 14, 2, 40, 6, True)
    assert type(wrong) is tuple
    incorrect = cast(tuple[object, ...], wrong)
    assert incorrect[5] == 34 and incorrect[7:] == (31, 8, 4, 0, 0, 0)
    wrong_output = incorrect[2]
    assert type(wrong_output) is bytes
    assert open_h_pair.checked_radix_window(
        encoded_source(5), 14, 2, 40, regular, 6, reserve_certificate=reserve
    ) == tuple(wrong_output)


@pytest.mark.requires_native
@pytest.mark.parametrize("field", (5, 7, 8, 9, 10, 11, 12))
def test_native_periodic_metadata_rejects_tampering(field: int) -> None:
    module = kernels.reflected_multiply_module()
    assert module is not None
    periodic = getattr(module, "checked_periodic_radix_window", None)
    assert callable(periodic)
    packet: object = periodic(encoded_source(), 14, 2, 40, 6, True)
    assert type(packet) is tuple
    fields = list(cast(tuple[object, ...], packet))
    value = fields[field]
    assert type(value) is int
    fields[field] = value + 1
    checker = private_test_attribute(open_h_pair, "_check_window")
    assert callable(checker)
    with pytest.raises(ValueError, match="periodic H accounting"):
        checker(
            encoded_source(),
            14,
            2,
            40,
            tuple(fields),
            0 if sys.version_info >= (3, 13) else 2,
            6,
            False,
            None,
            True,
        )


@pytest.mark.requires_native
def test_native_periodic_producer_preserves_tight_budget(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    rich, tight, calls = traced_reads()
    assert rich == tight == (0,) * 24 + (9, 4, 9, 4)
    assert calls == ["checked_periodic_radix_window", "checked_radix_window"]
