"""Hold a live staging lease for an interrupted subprocess test."""

import sys
import time
from pathlib import Path
from unittest.mock import patch

from devtools.checks import package_scratch

if __name__ == "__main__":
    registry = Path(sys.argv[1])
    with patch.object(package_scratch, "_registry", return_value=registry):
        lease = package_scratch.claim_package_scratch(registry)
        print(lease.path, flush=True)
        time.sleep(60)
