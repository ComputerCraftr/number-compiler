"""Subprocess fixture for testing validation turn retirement."""

import sys
import time

if __name__ == "__main__":
    if sys.argv[1] == "wait":
        time.sleep(20)
    else:
        raise SystemExit(int(sys.argv[1]))
