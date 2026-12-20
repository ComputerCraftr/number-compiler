import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
import number_compiler
import number_compiler.api as api

assert "number_compiler.api.number_api" not in sys.modules
assert set(number_compiler.__all__) <= set(dir(number_compiler))
assert "number_compiler.api.number_api" not in sys.modules
from number_compiler.api.number_api import NumberCompiler  # noqa: E402

assert number_compiler.NumberCompiler is api.NumberCompiler is NumberCompiler
assert number_compiler.NumberCompiler is NumberCompiler
for facade in (number_compiler, api):
    try:
        getattr(facade, "resolve_export")  # noqa: B009
    except AttributeError:
        pass
    else:
        raise AssertionError("private export resolver exposed on public facade")
try:
    getattr(number_compiler, "not_a_public_export")  # noqa: B009
except AttributeError:
    pass
else:
    raise AssertionError("unknown public export accepted")
