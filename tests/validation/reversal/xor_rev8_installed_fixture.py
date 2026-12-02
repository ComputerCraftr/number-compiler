"""Verify installed octal XOR source reads with physical execution forbidden."""

import sys
from pathlib import Path
from typing import Never
from unittest.mock import patch

import number_compiler
from number_compiler import NumberCompiler, Xor2Rev8TermQuery, Xor3Rev8TermQuery
from number_compiler.sequences.xor_rev8.term import XorRev8Term


def forbid(*args: object, **kwargs: object) -> Never:
    raise AssertionError("a source-issued band constructed an endpoint")


def main() -> None:
    assert number_compiler.__file__ is not None
    assert (
        Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    )
    compiler = NumberCompiler(shared_cache=False)
    index = 10**100
    with (
        patch.object(XorRev8Term, "_literal", forbid),
        patch.object(XorRev8Term, "materialize", forbid),
    ):
        two = compiler.project(Xor2Rev8TermQuery(index, seed=3, max_fallback_steps=0))
        three = compiler.project(Xor3Rev8TermQuery(index, seed=1, max_fallback_steps=0))
        assert two.read_digit_band(index - 1, 4) == (1, 0, 0, 0)
        assert two.digit(0) == 7
        assert three.read_digit_band(0, 4) == (3, 0, 0, 0)
        assert three.read_digit_band((index - 1) // 2, 3) == (1, 0, 0)
        for term in (two, three):
            metrics = term.execution_metrics()
            assert metrics is not None
            work = dict(metrics.construction.xor_rev8_work or ())
            assert work
            assert (
                not {
                    "literal_steps",
                    "literal_endpoints",
                    "cartier_endpoints",
                    "translation_value_builds",
                }
                & work.keys()
            )


if __name__ == "__main__":
    main()
