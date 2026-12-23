"""Release packaging normalizes wheel timestamps and Darwin debug-map paths."""

from devtools.checks.package_release import reproducible_wheel_environment


def test_release_build_uses_fixed_zip_epoch_and_preserves_overrides() -> None:
    base = {"SOURCE_DATE_EPOCH": "999999999", "LDFLAGS": "-Wl,-dead_strip"}
    overrides = {"NUMBER_COMPILER_ENABLE_EXAMPLE": "1"}
    actual = reproducible_wheel_environment(base, overrides, platform="darwin")
    assert actual["SOURCE_DATE_EPOCH"] == "315532800"
    assert actual["LDFLAGS"] == "-Wl,-dead_strip -Wl,-S"
    assert actual["NUMBER_COMPILER_ENABLE_EXAMPLE"] == "1"
    assert base == {"SOURCE_DATE_EPOCH": "999999999", "LDFLAGS": "-Wl,-dead_strip"}


def test_other_platforms_do_not_inherit_darwin_linker_flags() -> None:
    actual = reproducible_wheel_environment({}, {}, platform="linux")
    assert actual["SOURCE_DATE_EPOCH"] == "315532800"
    assert "LDFLAGS" not in actual
