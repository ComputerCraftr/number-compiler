import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from unittest.mock import patch

patch.dict(
    sys.modules, {"number_compiler.sequences.antihydra.mahler_action": None}
).start()
from number_compiler.api.cli import main  # noqa: E402

raise SystemExit(main(sys.argv[1:]))
