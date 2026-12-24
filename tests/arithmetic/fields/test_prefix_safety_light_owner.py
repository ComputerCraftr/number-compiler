"""The scalar action keeps one identity and does not load ledger owners."""

import os
import subprocess
import sys

from number_compiler.arithmetic.fields import consumer_pullback, prefix_safety


def test_prefix_safety_is_reexported_without_duplicate_identity() -> None:
    assert consumer_pullback.PrefixSafety is prefix_safety.PrefixSafety
    assert (
        consumer_pullback.compose_prefix_safety_values
        is prefix_safety.compose_prefix_safety_values
    )
    assert prefix_safety.PrefixSafety(-1, -1).first_failing_copy(3, 5) == 3


def test_finite_h_import_does_not_load_consumer_arena() -> None:
    code = (
        "import sys; "
        "import number_compiler.sequences.even_reverse.finite_h_runtime; "
        "assert 'number_compiler.arithmetic.fields.consumer_pullback' not in sys.modules"
    )
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    subprocess.run([sys.executable, "-B", "-c", code], check=True, env=env)
