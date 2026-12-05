"""Isolated native continued-fraction controls."""

from __future__ import annotations


def main() -> None:
    import os
    import pathlib
    import sys
    import sysconfig
    from importlib import import_module
    from types import FrameType

    import number_compiler

    native = import_module("number_compiler.kernels._cf_continuant")

    if sys.argv.pop(1) == "installed":
        roots = [
            pathlib.Path(sysconfig.get_path(key)).resolve()
            for key in ("purelib", "platlib")
        ]
        for path in (number_compiler.__file__, native.__file__):
            assert path is not None and any(
                pathlib.Path(path).resolve().is_relative_to(root) for root in roots
            )
    from number_compiler.api.cli import main
    from number_compiler.sequences.antihydra import mahler_cf_reciprocal_tile as tile

    calls: list[int] = []
    banks: list[int] = []
    paired: list[int] = []
    indexed: list[int] = []
    fused = hasattr(native, "indexed_pair")
    opens: list[tuple[int, int, int]] = []
    select = tile.reciprocal_row_interval

    def watch(q: int, t: int, width: int, start: int, count: int) -> int:
        if q == 5**38 and t == 1:
            opens.append((width, start, count))
            if os.environ.get("NUMBER_COMPILER_ENABLE_CF_CONTINUANT") == "1":
                assert not fused and opens == [(28, 0, 22)], (
                    "issued head reopened during descent"
                )
        return select(q, t, width, start, count)

    tile.reciprocal_row_interval = watch

    def trace(frame: FrameType, event: str, arg: object) -> None:
        if event == "c_call" and arg is native.ordered_product:
            calls.append(1)
        if event == "c_call" and arg is native.ordered_prefix_bank:
            banks.append(1)
        if event == "c_call" and fused:
            if arg is native.settled_four:
                paired.append(1)
            if arg is native.indexed_pair:
                indexed.append(1)

    sys.setprofile(trace)
    try:
        status = main(sys.argv[1:])
    finally:
        sys.setprofile(None)
    print(
        "NATIVE_C_CALLS",
        len(calls),
        len(banks),
        len(opens),
        len(paired),
        len(indexed),
        int(fused),
        file=sys.stderr,
    )
    raise SystemExit(status)


if __name__ == "__main__":
    main()
