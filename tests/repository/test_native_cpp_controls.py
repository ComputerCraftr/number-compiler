"""Native oracle commands retain their explicit compiler and QA profile."""

from pathlib import Path
from unittest.mock import patch

import pytest

from tests.support.native_cpp import compile_cpp


@pytest.mark.parametrize(
    ("compiler", "flags", "timeout"),
    (
        ("c++", ("-O2", "-Wall", "-Wextra", "-Werror"), 60),
        ("custom-c++", ("-O3", "-Wall", "-Wextra", "-Werror"), 15),
        ("custom-c++", ("-O3",), 15),
    ),
)
def test_compiler_profile_is_preserved(
    compiler: str, flags: tuple[str, ...], timeout: int
) -> None:
    source, output, cwd = Path("oracle.cpp"), Path("oracle"), Path("work")
    with patch("tests.support.native_cpp.subprocess.run") as run:
        compile_cpp(
            source, output, compiler=compiler, flags=flags, cwd=cwd, timeout=timeout
        )
    run.assert_called_once_with(
        [compiler, "-std=c++20", *flags, str(source), "-o", str(output)],
        cwd=cwd,
        env=None,
        check=True,
        timeout=timeout,
    )
