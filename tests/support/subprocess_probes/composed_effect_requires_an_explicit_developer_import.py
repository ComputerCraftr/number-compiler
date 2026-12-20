import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

import number_compiler

before = "devtools.verification.block_runtime" in sys.modules
root_export = hasattr(number_compiler, "ComposedBlockEffect")
from devtools.verification.block_composed import ComposedBlockEffect  # noqa: E402

print(
    json.dumps(
        (
            before,
            root_export,
            ComposedBlockEffect.__name__,
            "devtools.verification.block_runtime" in sys.modules,
        )
    )
)
