import json
import sys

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
