import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
import importlib.abc


class ForbidProof(importlib.abc.MetaPathFinder):
    def find_spec(
        self, fullname: str, path: object = None, target: object = None
    ) -> None:
        if fullname == "devtools" or fullname.startswith("devtools."):
            raise AssertionError("production imported exact oracle: " + fullname)
        return None


sys.meta_path.insert(0, ForbidProof())
import number_compiler  # noqa: E402
from number_compiler import PoweredCollatzTerm, ReverseAddPoweredTerm  # noqa: E402

for generations in (0, 1, 20, 64):
    term = ReverseAddPoweredTerm(196, generations)
    scalar = 196
    for _ in range(generations):
        scalar += int(str(scalar)[::-1])
    expected = str(scalar)
    for _ in range(2):
        assert term.digit(0) == int(expected[-1])
        assert term.width() == len(expected)
    assert term.metrics().exact_endpoint_nodes == 0
from number_compiler import CanonicalSequenceCompiler, ReverseAddSequenceSpec  # noqa: E402

diagnostic = CanonicalSequenceCompiler().compile_diagnostic(
    ReverseAddSequenceSpec(196, 10, 24)
)
assert not hasattr(diagnostic, "live_rows_average")
assert not hasattr(diagnostic, "live_rows_max")
assert not hasattr(diagnostic, "carry_reset_max_bits")
collatz = PoweredCollatzTerm(27, 16)
assert collatz.digit(0) == collatz.digit(0)
assert collatz.width() == collatz.width()
assert not any(
    name == "devtools" or name.startswith("devtools.") for name in sys.modules
)
for name in (
    "ReverseAddCarrySlab",
    "ReverseAddCarryCutState",
    "ReverseAddForcingMorphismArena",
    "ReverseAddAffineActionArena",
    "CarryPortAction",
):
    assert not hasattr(number_compiler, name), name
