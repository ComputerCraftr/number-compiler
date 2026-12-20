"""Emit proof progress events during a guarded timeout."""

import signal
import sys
import time
from pathlib import Path

path = Path(sys.argv[1])
records = bytes.fromhex(sys.argv[2])
late = bytes.fromhex(sys.argv[3])


def terminate(_signal: int, _frame: object) -> None:
    with path.open("ab") as stream:
        stream.write(late)
    raise SystemExit(0)


signal.signal(signal.SIGTERM, terminate)
path.write_bytes(records)
print("Building Target", flush=True)
time.sleep(5)
