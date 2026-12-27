"""The real-source window resolves one shared native backend per query."""

from types import SimpleNamespace

import pytest

from number_compiler.arithmetic.fields.certified_real import (
    CertifiedReal,
    EOffset,
    golden_ratio,
)
from number_compiler.sequences.double_reverse import open_h_pair, radix_window


@pytest.mark.parametrize("source", (EOffset(120), golden_ratio()))
@pytest.mark.parametrize(("pairs", "start", "count"), ((2, 0, 6), (32, -42, 40)))
def test_missing_backend_resolved_once_and_scalar_result_preserved(
    source: CertifiedReal,
    pairs: int,
    start: int,
    count: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    kwargs = dict(
        max_steps=64, max_state_bits=4096, max_work=1_000_000, radix=6, multiplier=2
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(source, 2 * pairs, start, count, **kwargs)
    calls: list[int] = []

    def missing() -> None:
        calls.append(1)
        return None

    monkeypatch.setattr(open_h_pair, "reflected_multiply_module", missing)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    assert (
        radix_window.root_even_band(source, 2 * pairs, start, count, **kwargs)
        == expected
    )
    assert calls == [1]


def test_real_resolver_preserves_fallback_and_failure(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def real(*args: object) -> None:
        return None

    def checked(*args: object) -> None:
        return None

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(
            certified_real_radix_window=real, checked_radix_window=checked
        ),
    )
    assert open_h_pair.resolve_real_or_checked_window(allow_real=True) == (real, None)
    assert open_h_pair.resolve_real_or_checked_window(allow_real=False) == (
        None,
        checked,
    )
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(checked_radix_window=checked),
    )
    assert open_h_pair.resolve_real_or_checked_window(allow_real=True) == (
        None,
        checked,
    )

    def broken() -> None:
        raise ModuleNotFoundError("missing dependency", name="nested_dependency")

    monkeypatch.setattr(open_h_pair, "reflected_multiply_module", broken)
    with pytest.raises(ModuleNotFoundError, match="missing dependency"):
        open_h_pair.resolve_real_or_checked_window(allow_real=True)
