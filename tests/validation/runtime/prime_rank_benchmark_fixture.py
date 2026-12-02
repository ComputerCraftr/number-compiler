"""Replay paired prime requests in a fresh installed interpreter."""

from __future__ import annotations

import json
import sys
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from time import perf_counter
from typing import cast

from number_compiler.api.cli import main as cli


def main() -> None:
    arguments: object = json.loads(sys.argv[1])
    if type(arguments) is not list:
        raise ValueError("prime benchmark requires an argument list")
    argv: list[str] = []
    for item in cast(list[object], arguments):
        if type(item) is not str:
            raise ValueError("prime benchmark arguments must be strings")
        argv.append(item)
    samples = int(sys.argv[2])
    bypass = sys.argv[3] == "bypass"
    interactive = sys.argv[4:] == ["interactive"]
    rows: list[dict[str, object]] = []
    for _ in range(samples + 1):
        if interactive and sys.stdin.readline().strip() != "run":
            raise RuntimeError("missing paired benchmark request")
        stdout, stderr = StringIO(), StringIO()
        started = perf_counter()
        with redirect_stdout(stdout), redirect_stderr(stderr):
            status = cli(argv, shared_cache=not bypass)
        elapsed = perf_counter() - started
        if status != 0 or stderr.getvalue():
            raise RuntimeError((status, stderr.getvalue()))
        packet = json.loads(stdout.getvalue())
        row = {
            "seconds": elapsed,
            "value": packet["value"],
            "metrics": packet["info"]["metrics"],
        }
        rows.append(row)
        if interactive:
            print(json.dumps(row), flush=True)
    if not interactive:
        print(json.dumps(rows))


if __name__ == "__main__":
    main()
