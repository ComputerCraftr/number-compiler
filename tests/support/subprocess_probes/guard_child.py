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
        from importlib.util import module_from_spec, spec_from_file_location

        spec = spec_from_file_location("sample", Path(sys.argv[2]) / "sample.py")
        assert spec is not None and spec.loader is not None
        spec.loader.exec_module(module_from_spec(spec))
        print(os.environ["NUMBER_COMPILER_PROOF_GENERATION"])
    elif mode == "sleep":
        time.sleep(30)
    elif mode == "pid_sleep":
        print(os.getpid(), flush=True)
        time.sleep(30)
    elif mode == "pass":
        return
    elif mode == "detached":
        os.setsid()
        time.sleep(30)
    elif mode == "detached_late":
        os.setsid()
        time.sleep(0.2)
        child = subprocess.Popen([sys.executable, __file__, "sleep"])
        print(child.pid, flush=True)
        time.sleep(30)
    elif mode in {"launch_detached", "launch_detached_quiet", "launch_late"}:
        child_mode = "detached_late" if mode == "launch_late" else "detached"
        child = subprocess.Popen([sys.executable, __file__, child_mode])
        if mode != "launch_detached_quiet":
            print(child.pid, flush=True)
        time.sleep(30)
    elif mode == "orphan":
        child = subprocess.Popen(
            [sys.executable, __file__, "sleep"], stdout=subprocess.DEVNULL
        )
        print(child.pid, flush=True)
        time.sleep(1)
    elif mode == "fail":
        raise AssertionError("must not start")
    elif mode == "slow":
        print("Running Slow", flush=True)
        time.sleep(30)
    elif mode == "slow_tree":
        child = subprocess.Popen(
            [sys.executable, __file__, "sleep"], stdout=subprocess.DEVNULL
        )
        print("Running Slow", flush=True)
        print(os.getpid(), flush=True)
        print(child.pid, flush=True)
        time.sleep(30)
    elif mode == "problem":
        print("Building Problem", flush=True)
        print("Problem FAILED", flush=True)
        raise SystemExit(7)
    elif mode == "large_output":
        print("x" * 4096)
    elif mode == "small_output":
        print("small")
    elif mode == "ready":
        print("ready", flush=True)
        time.sleep(30)
    elif mode == "background":
        child = subprocess.Popen([sys.executable, __file__, "sleep"])
        print(child.pid, flush=True)
    elif mode == "tmpdir":
        print(os.environ["TMPDIR"])
        raise SystemExit(int(sys.argv[2]))
    elif mode == "wait_children":
        children = [
            subprocess.Popen([sys.executable, __file__, "short_sleep"])
            for _ in range(2)
        ]
        for child in children:
            child.wait()
    elif mode == "short_sleep":
        time.sleep(3)
    elif mode == "gil_sleep":
        import ctypes

        ctypes.PyDLL(None).sleep(3)
    elif mode == "exit99":
        raise SystemExit(99)
    elif mode == "guard_context":
        from devtools.checks.process_guard import guard_context_is_live

        print(guard_context_is_live(os.environ))
    elif mode == "grandchild":
        result = subprocess.run(
            [
                sys.executable,
                "-m",
                "tests.support.subprocess_probes.guard_child",
                "guard_context",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        print(result.stdout.strip())
    else:
        raise ValueError(f"Unknown mode {mode}")


if __name__ == "__main__":
    main()
