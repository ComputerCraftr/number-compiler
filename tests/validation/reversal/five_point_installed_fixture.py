"""Run the installed five-reversal digit demand with work attribution."""

import json
import sys
from importlib.metadata import distribution
from pathlib import Path
from types import CodeType, FrameType, FunctionType
from typing import cast

from number_compiler.api.number_api import NumberCompiler
from number_compiler.api.query_types import FiveReverseTermQuery
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.hashlife.execution.tile_scheduler import TileScheduler
from number_compiler.sequences.five_reverse import pointed_four_tick_digit as receiver
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def endpoint_entry_code() -> CodeType:
    entry: object = vars(FiveReverseTerm)["_endpoint_value"]
    assert isinstance(entry, FunctionType)
    return entry.__code__


def main() -> None:
    dist = distribution("number-compiler")
    assert receiver.__file__ is not None
    module = Path(receiver.__file__).resolve()
    assert any(
        Path(str(dist.locate_file(entry))).resolve() == module
        for entry in dist.files or ()
    )
    source, coordinate, bits, repeats = (int(arg) for arg in sys.argv[1:5])
    bounded = sys.argv[5:] == ["bounded"]
    counts = dict(
        actions=0, source_reads=0, guard_reads=0, cones=0, endpoints=0, steps=0
    )
    counters = {
        receiver.five_four_tick_digit.__code__: "actions",
        receiver.five_receiving_alignment.__code__: "guard_reads",
        TileScheduler.source_image.__code__: "cones",
        endpoint_entry_code(): "endpoints",
        FiveReverseTerm.step_value.__code__: "steps",
    }

    def observe(frame: FrameType, event: str, result: object) -> None:
        code = frame.f_code
        if (
            event == "return"
            and code is digits_lsd.__code__
            and frame.f_back is not None
            and frame.f_back.f_code is receiver.pointed_four_tick_digit.__code__
        ):
            assert isinstance(result, tuple)
            counts["source_reads"] += len(cast(tuple[object, ...], result))
        if event == "call" and (counter := counters.get(code)) is not None:
            counts[counter] += 1

    compiler = NumberCompiler(
        max_context_nodes=10000 if bounded else None,
        max_cache_entries=20000 if bounded else None,
    )
    sys.setprofile(observe)
    try:
        query = FiveReverseTermQuery(4, seed=source, max_state_bits=bits)
        digit = compiler.project_digit(query, coordinate)
        for _ in range(repeats):
            assert compiler.project_digit(query, coordinate) == digit
    except BlockContextBudgetExceeded as exc:
        packet: dict[str, object] = {"error": str(exc)}
    else:
        packet = {"digit": digit}
    finally:
        sys.setprofile(None)
        compiler.clear_powered_cache()
    print(json.dumps({**packet, "work": counts}))


if __name__ == "__main__":
    main()
