"""Direct packed-leaf controls for both decimal multipliers."""

from pathlib import Path

import pytest

from tests.support.native_cpp import run_cpp_control

pytestmark = pytest.mark.validation


@pytest.mark.parametrize(
    ("source", "flags"),
    [
        ("native_dense_macro_leaf.cpp", ("NUMBER_COMPILER_TEST_MACRO_REFUSAL",)),
        ("native_cartier_cap.cpp", ("NUMBER_COMPILER_TEST_ACTION_CAP",)),
        ("native_spatial_boundary.cpp", ()),
        ("native_paired_boolean.cpp", ()),
    ],
)
def test_packed_leaf_and_periodic_words(
    tmp_path: Path, source: str, flags: tuple[str, ...]
) -> None:
    fixture = Path(__file__).with_name(source)
    native = fixture.resolve().parents[3] / "src/number_compiler/kernels/native_reverse"
    extra = (
        (native / "reflected_multiply_engine.cpp",)
        if source == "native_spatial_boundary.cpp"
        else ()
    )
    output = run_cpp_control(
        fixture,
        tmp_path / fixture.stem,
        includes=(native,),
        defines=flags,
        linked_sources=extra,
    )
    if source == "native_spatial_boundary.cpp":
        totals = output.strip().splitlines()[-1].split(",")
        assert totals[:-1] == ["total", "444440", "1784192", "111076", "5000"]
        assert int(totals[-1]) > 0
