"""Trace installed rotor dispatch without changing the installed extension."""

import argparse
import hashlib
import json
import os
import sys
from pathlib import Path
from types import ModuleType

import number_compiler
from number_compiler import (
    DoubleReverseTermQuery,
    FiveReverseTermQuery,
    NumberCompiler,
    kernels,
)
from number_compiler.api.reverse_payloads import (
    DoubleReverseTermPayload,
    FiveReverseTermPayload,
)


class NativeTrace:
    """Count every callable exported by the reflected native module."""

    def __init__(self, module: ModuleType) -> None:
        self.module = module
        self.calls: list[str] = []

    def __getattr__(self, name: str) -> object:
        value: object = getattr(self.module, name)
        if not callable(value):
            return value

        def invoke(*args: object) -> object:
            self.calls.append(name)
            return value(*args)

        return invoke


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--multiplier", type=int, choices=(2, 5), required=True)
    parser.add_argument("--mode", choices=("native", "pure"), required=True)
    parser.add_argument("--case", choices=("rotor", "short", "miss"), required=True)
    parser.add_argument("--cache", choices=("fresh", "polluted"), required=True)
    args = parser.parse_args()
    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise ValueError("probe did not import the installed package")
    for name in ("NUMBER_COMPILER_ENABLE_5REV10_NATIVE",):
        os.environ.pop(name, None)
    os.environ.update(
        NUMBER_COMPILER_ENABLE_NATIVE_REVERSE="1",
        NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE="1",
        NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5="1",
        NUMBER_COMPILER_EXPERIMENTAL_PERIODIC_ROTOR="1",
    )
    module = kernels.reflected_multiply_module()
    trace = NativeTrace(module) if module is not None else None
    if args.mode == "native" and (
        trace is None or not callable(getattr(module, "periodic_rotor_splice", None))
    ):
        raise ValueError("native rotor binding missing")
    if args.mode == "pure" and module is not None:
        raise ValueError("pure wheel unexpectedly has native binding")
    if trace is not None:
        kernels.reflected_multiply_module = lambda: trace  # type: ignore[assignment]
    motif = (
        ("4158" if args.multiplier == 2 else "5148") if args.case != "miss" else "1234"
    )
    seed = int(motif * 300)
    ticks = 15 if args.case == "short" else 257
    expected = seed
    for _ in range(ticks):
        expected = args.multiplier * int(str(expected)[::-1])
    query = DoubleReverseTermQuery if args.multiplier == 2 else FiveReverseTermQuery
    compiler = NumberCompiler(shared_cache=False)
    if args.cache == "polluted":
        for index in range(8):
            compiler.project(query(32, seed=100 + index)).materialize(max_bits=4096)
        if trace is not None:
            trace.calls.clear()
    result = compiler.project(query(ticks, seed=seed, max_state_bits=50000))
    payload = result.payload
    if not isinstance(payload, (DoubleReverseTermPayload, FiveReverseTermPayload)):
        raise ValueError("unexpected installed rotor payload")
    try:
        actual = result.materialize(max_bits=50000)
        if actual != expected:
            raise AssertionError("installed rotor output differs from literal")
        counters = dict(payload.term.resource_ledger.counters)
        calls_before_warm = [] if trace is None else list(trace.calls)
        if result.materialize(max_bits=50000) != actual:
            raise AssertionError("warm owner changed the result")
        if trace is not None and trace.calls != calls_before_warm:
            raise AssertionError("warm owner repeated a native call")
        print(
            json.dumps(
                {
                    "calls": [] if trace is None else trace.calls,
                    "counters": counters,
                    "sha256": hashlib.sha256(str(actual).encode()).hexdigest(),
                },
                sort_keys=True,
            )
        )
    finally:
        payload.term.dispose()
        compiler.clear_powered_cache()


if __name__ == "__main__":
    main()
