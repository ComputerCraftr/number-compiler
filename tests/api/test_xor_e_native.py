"""Native e admission preserves the independent checked fallback."""

from types import SimpleNamespace

import pytest

from number_compiler import NumberCompiler, kernels
from number_compiler.arithmetic.fields.certified_real import EOffset
from number_compiler.sequences.xor_rev8.fixed_marker_native_query import e_query


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize("offset", (0, 120))
def test_e_backend_absence_keeps_real_source_result(
    multiplier: int, offset: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = EOffset(offset)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_E_QUERY", raising=False)
    expected = (
        NumberCompiler(shared_cache=False).xor_real(source, multiplier).high_support()
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_E_QUERY", "1")
    monkeypatch.setattr(kernels, "octal_word_module", lambda: None)
    assert (
        NumberCompiler(shared_cache=False).xor_real(source, multiplier).high_support()
        == expected
    )


def test_e_admission_declines_before_native_on_unsupported_budgets(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden() -> None:
        raise AssertionError("unadmitted e source resolved the native backend")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_E_QUERY", "1")
    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    for source, bits, work, tail in (
        (EOffset(4096), 4096, 100_000, 512),
        (EOffset(), 255, 100_000, 512),
        (EOffset(), 4096, 99_999, 512),
        (EOffset(), 4096, 100_000, 7),
    ):
        assert e_query(source, 2, 8, 24, bits, work, tail) is None


def test_e_query_rejects_invalid_native_work_packet(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def malformed(*_args: int) -> tuple[object, ...]:
        return ((), 0, 8, 0, 0, 2, 2, 1, 5, 2, 1)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_E_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_e_query_action=malformed),
    )
    with pytest.raises(ValueError, match="e source accounting"):
        e_query(EOffset(), 2, 8, 24, 4096, 100_000, 512)
