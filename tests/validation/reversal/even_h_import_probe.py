"""Verify lazy imports and pure-wheel fallback in a fresh interpreter."""

import os
import sys
from unittest.mock import patch

from number_compiler.sequences.even_reverse import (
    core,
    finite_h_runtime,
    wide_h_scratch,
)


def main() -> None:
    if "number_compiler.arithmetic.fields.consumer_pullback" in sys.modules:
        raise AssertionError("finite chart loaded the consumer arena")
    os.environ["NUMBER_COMPILER_EXPERIMENTAL_EVEN_H"] = "1"
    os.environ["NUMBER_COMPILER_EXPERIMENTAL_EVEN_H_WIDE"] = "1"
    with (
        patch.object(finite_h_runtime, "native_module", return_value=None),
        patch.object(wide_h_scratch, "native_module", return_value=None),
    ):
        core.nth(1, 512, 6, 2, max_steps=512, max_bits=4096, max_scratch_nodes=4096)
    if "number_compiler.resources.ledger" in sys.modules:
        raise AssertionError("pure fallback loaded the ledger")


if __name__ == "__main__":
    main()
