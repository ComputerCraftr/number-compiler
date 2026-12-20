"""Small processes used to exercise guarded subprocess execution."""

import os
import subprocess
import sys
import time
from pathlib import Path


def main() -> None:
    mode = sys.argv[1]
    if mode == "done":
        print("done")
        time.sleep(0.15)
    elif mode == "cwd":
        print(Path.cwd())
    elif mode == "environment":
        print(os.environ[sys.argv[2]])
    elif mode == "generation":
        sys.path.insert(0, sys.argv[2])
        __import__("sample")
        print(os.environ["NUMBER_COMPILER_PROOF_GENERATION"])
    elif mode == "sleep":
        time.sleep(30)
    elif mode == "pid_sleep":
        print(os.getpid(), flush=True)
        time.sleep(30)
    elif mode == "pass":
        return
    elif mode == "guard_context":
        sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
        from devtools.checks.process_guard import guard_context_is_live

        print(guard_context_is_live(os.environ))
    elif mode == "grandchild":
        result = subprocess.run(
            [sys.executable, __file__, "guard_context"],
            check=True,
            capture_output=True,
            text=True,
        )
        print(result.stdout.strip())
    else:
        raise ValueError(f"Unknown mode {mode}")


if __name__ == "__main__":
    main()
