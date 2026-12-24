"""Installed-wheel-only controls for the bounded cyclic interior binding."""

import importlib
import importlib.util
import json
import sys
from pathlib import Path


def literal(
    source: bytes, radix: int, multiplier: int, steps: int
) -> tuple[bytes, bytes]:
    divisor = radix // multiplier
    row = source
    ports = bytearray()
    for _ in range(steps):
        next_row = bytearray()
        for index, current in enumerate(row):
            previous = row[index - 1]
            lp, hp = previous % radix, previous // radix
            lo, hi = current % radix, current // radix
            before = (multiplier * hp + lp // divisor) % radix
            first = (multiplier * lo + hp // divisor) % radix
            second = (multiplier * hi + lo // divisor) % radix
            low = (multiplier * before + first // divisor) % radix
            high = (multiplier * first + second // divisor) % radix
            next_row.append(low + radix * high)
            for c1, c2, r1, r2 in (
                (hp // divisor, first // divisor, hp % divisor, before % divisor),
                (lo // divisor, second // divisor, lo % divisor, first % divisor),
            ):
                ports.append((((c1 * multiplier + c2) * divisor + r1) * divisor) + r2)
        row = bytes(next_row)
    return row, bytes(ports)


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in {"native", "pure"}:
        raise ValueError("expected native or pure")
    package = importlib.import_module("number_compiler")
    package_file = package.__file__
    if not isinstance(package_file, str):
        raise RuntimeError("installed package does not expose its file")
    path = Path(package_file).resolve()
    if not path.is_relative_to(Path(sys.prefix).resolve()):
        raise RuntimeError("package was not imported from the installed environment")
    module_name = "number_compiler.kernels._reflected_multiply"
    if sys.argv[1] == "pure":
        if importlib.util.find_spec(module_name) is not None:
            raise AssertionError("pure wheel unexpectedly has a native binding")
        print(json.dumps({"mode": "pure", "native_binding": False}))
        return
    native = importlib.import_module(module_name)
    native_file = native.__file__
    if not isinstance(native_file, str):
        raise RuntimeError("native binding does not expose its file")
    if not Path(native_file).resolve().is_relative_to(Path(sys.prefix).resolve()):
        raise RuntimeError("native binding is not installed in this environment")
    cases = ((6, 2), (6, 3), (14, 2), (10, 2), (10, 5))
    for radix, multiplier in cases:
        source = bytes((1, radix * radix - 1, radix + 2))
        row, ports = literal(source, radix, multiplier, 4)
        assert native.packed_even_h_batch(source, radix, multiplier, 4, 24) == (
            row,
            ports,
        )
        assert native.packed_even_h_batch(source, radix, multiplier, 4, 0) == (row, b"")
        for args, error in (
            ((source, radix, multiplier, 4, 23), ValueError),
            ((bytes((255,)), radix, multiplier, 1, 2), ValueError),
            ((source, radix, multiplier, -1, 2), ValueError),
            ((source, radix, multiplier, True, 2), TypeError),
        ):
            try:
                native.packed_even_h_batch(*args)
            except error:
                pass
            else:
                raise AssertionError(f"binding accepted invalid arguments: {args!r}")
    print(json.dumps({"mode": "native", "families": len(cases), "binding": True}))


if __name__ == "__main__":
    main()
