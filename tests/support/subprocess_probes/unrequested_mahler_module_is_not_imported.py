import sys
from unittest.mock import patch

patch.dict(
    sys.modules, {"number_compiler.sequences.antihydra.mahler_action": None}
).start()
from number_compiler.api.cli import main  # noqa: E402

raise SystemExit(main(sys.argv[1:]))
