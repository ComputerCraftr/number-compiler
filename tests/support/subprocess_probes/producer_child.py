"""Silent, signalled, and importing children for the real runner."""

import importlib
import os
import signal
import sys
import time
from pathlib import Path

mode = sys.argv[1]
if mode == "signal":
    os.kill(os.getpid(), signal.SIGTERM)
elif mode == "wait":
    Path(sys.argv[2]).write_text("ready")
    time.sleep(30)
elif mode == "installed":
    assert importlib.import_module("no_bytecode_probe").answer == 42
elif mode == "environment":
    importlib.import_module(sys.argv[2])
    print(sys.dont_write_bytecode, os.environ.get("PIP_NO_COMPILE"))
else:
    raise SystemExit(int(mode))
