"""The review replay does not authorize mixed changes."""

import pytest

from devtools.checks.native_integration_receipt import checked_paths

_NATIVE = ":100644 100644 abc def M\0src/number_compiler/kernels/native_reverse/reflected_multiply_engine.cpp\0"
_TEST = ":000000 100644 000 def A\0tests/validation/reversal/native_packed_even_h.cpp\0"


def test_native_change_with_control() -> None:
    assert checked_paths(_NATIVE + _TEST) == [
        "src/number_compiler/kernels/native_reverse/reflected_multiply_engine.cpp",
        "tests/validation/reversal/native_packed_even_h.cpp",
    ]


@pytest.mark.parametrize(
    "diff",
    [
        "",
        _NATIVE,
        _TEST,
        _NATIVE + _TEST + ":100644 100644 a b M\0pyproject.toml\0",
        _NATIVE + _TEST.replace("100644", "120000"),
        _NATIVE + _TEST.replace("native_packed_even_h.cpp", "conftest.py"),
        _NATIVE + _TEST.replace("tests/validation/reversal", "devtools/checks"),
    ],
)
def test_native_review_refuses_uncovered_changes(diff: str) -> None:
    with pytest.raises(ValueError):
        checked_paths(diff)
