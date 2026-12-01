"""Exercise source-certified wider diagonal reuse at the CLI boundary."""

from __future__ import annotations

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.resources.process_cache import (
    ProcessCache,
    temporary_process_cache,
)
from tests.sequences.antihydra.test_mahler_continued_fraction import literal_band_matrix


def test_cli_reuses_wide_diagonal_before_opening_native_or_children(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    import number_compiler.sequences.antihydra.mahler_continued_fraction as cf

    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", raising=False)
    cache = ProcessCache()
    prefix = [
        "antihydra",
        "--nth",
        "0",
        "--no-value",
        "--format",
        "json",
        "--info",
        "arithmetic.continued-fraction",
        "--continued-fraction-band",
    ]
    with temporary_process_cache(cache):
        assert main([*prefix, "256,64,32,32"]) == 0
        first = json.loads(capsys.readouterr().out)
        assert first["info"]["arithmetic.continued-fraction"]["matrix"] == [
            list(row) for row in literal_band_matrix(256, 64, 32, 32)
        ]

        def forbidden(*_args: object, **_kwargs: object) -> None:
            pytest.fail("a cached diagonal opened native, children or the full source")

        monkeypatch.setattr(cf, "pow", forbidden, raising=False)
        monkeypatch.setattr(cf, "compile_dyadic_ordered_band", forbidden)
        assert main([*prefix, "257,65,32,31"]) == 0
        following = json.loads(capsys.readouterr().out)
        assert following["info"]["arithmetic.continued-fraction"]["matrix"] == [
            list(row) for row in literal_band_matrix(257, 65, 32, 31)
        ]
        assert cache.stats().hits >= 1
    cache.reset()
