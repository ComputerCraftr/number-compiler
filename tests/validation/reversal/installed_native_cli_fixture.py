"""Run the installed console entry with measured native reversal calls.

Execute this file with the installed interpreter and ``-I``.  Native modules
must be files owned by the installed distribution, not an editable checkout.
"""

from __future__ import annotations

import json
import os
import sys
from collections.abc import Callable
from importlib import import_module
from importlib.metadata import Distribution, distribution
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import FrameType, ModuleType
from typing import Any, cast


def installed_manifest(dist: Distribution) -> frozenset[Path]:
    assert dist.files is not None
    return frozenset(Path(str(dist.locate_file(item))).resolve() for item in dist.files)


def assert_owned_module(owned: frozenset[Path], module: ModuleType) -> None:
    assert module.__file__ is not None
    actual = Path(module.__file__).resolve()
    assert actual in owned, f"{actual} is not owned by the installed distribution"


def profile_pointed_receiver(run: Callable[[list[str]], int], args: list[str]) -> int:
    from number_compiler.arithmetic.automata.slp_walks import symbol_at
    from number_compiler.sequences.double_reverse import temporal_hashlife_pointed
    from number_compiler.sequences.double_reverse.pointed_four_tick_digit import (
        four_tick_source_responses,
    )
    from number_compiler.sequences.double_reverse.temporal_hashlife import (
        DoubleReverseTemporalHashlife,
    )

    work = dict(receiving_actions=0, selected_source_reads=0, cone_calls=0)

    def profile(frame: FrameType, event: str, _value: object) -> None:
        if event != "call":
            return
        code = frame.f_code
        if code is four_tick_source_responses.__code__:
            work["receiving_actions"] += 1
        elif (
            code is DoubleReverseTemporalHashlife.cone_step_for_pointed_window.__code__
        ):
            work["cone_calls"] += 1
        elif (
            code is symbol_at.__code__
            and frame.f_back is not None
            and frame.f_back.f_code
            is temporal_hashlife_pointed.pointed_stencil.__code__
        ):
            work["selected_source_reads"] += 1

    sys.setprofile(profile)
    try:
        return run(args)
    finally:
        sys.setprofile(None)
        print("POINTED_WORK", json.dumps(work), file=sys.stderr)


def pointed_receiver_api(args: list[str]) -> int:
    from decimal import Decimal

    from number_compiler.api.number_api import NumberCompiler
    from number_compiler.api.query_types import DoubleReverseTermQuery

    source_path, position = args
    source = int(Decimal(Path(source_path).read_text(encoding="ascii")))
    compiler = NumberCompiler()
    try:
        digit = compiler.project_digit(
            DoubleReverseTermQuery(4, seed=source, max_state_bits=65536),
            int(position),
        )
        print(json.dumps({"digit": digit}))
    finally:
        compiler.clear_powered_cache()
    return 0


def c0_terminal_work(
    run: Callable[[list[str]], int], args: list[str], owned: frozenset[Path]
) -> int:
    from number_compiler.kernels import reflected_multiply_module
    from number_compiler.sequences.double_reverse import temporal_mixed_adic_consumer

    module: Any = reflected_multiply_module()
    calls: list[tuple[int, ...]] = []
    prefix_scans = 0
    if module is not None:
        assert_owned_module(owned, module)
        original = cast(
            Callable[[str, int], tuple[int, ...] | None], module.c0_terminal_border
        )

        def record(source: str, depth: int) -> tuple[int, ...] | None:
            result = original(source, depth)
            if result is not None:
                calls.append(result)
            return result

        module.c0_terminal_border = record

    def profile(frame: FrameType, event: str, _value: object) -> None:
        nonlocal prefix_scans
        if (
            event == "call"
            and frame.f_code is temporal_mixed_adic_consumer.source_entry_word.__code__
        ):
            prefix_scans += 1

    sys.setprofile(profile)
    try:
        return run(args)
    finally:
        sys.setprofile(None)
        print("C0_TERMINAL", json.dumps([calls, prefix_scans]), file=sys.stderr)


def certified_window_work(
    run: Callable[[list[str]], int], args: list[str], owned: frozenset[Path]
) -> int:
    from number_compiler.arithmetic.fields.certified_real import certified_scaled_floor
    from number_compiler.kernels import reflected_multiply_module
    from number_compiler.sequences.double_reverse import open_h_pair, radix_window

    module = reflected_multiply_module()
    if module is not None:
        assert_owned_module(owned, module)
    window = getattr(module, "checked_radix_window", None)
    pi_window = getattr(module, "pi_radix_window", None)
    real_window = getattr(module, "certified_real_radix_window", None)
    periodic_window = getattr(module, "checked_periodic_radix_window", None)
    if args[:1] == ["--check-native-sparse"]:
        del args[0]
        if not callable(window):
            print("SPARSE_WINDOW_MISSING", file=sys.stderr)
            return 2
        full = window(176, 10, 5, 96, 32)
        compact = window(176, 10, 5, 96, 32, True)
        if type(full) is not tuple or type(compact) is not tuple:
            raise AssertionError("native sparse window returned a malformed packet")
        if compact[:5] != full[:5] or compact[6:] != full[6:]:
            raise AssertionError("native sparse window changed the checked action")
        if compact[5] != 64 or full[5] != 1008:
            raise AssertionError(
                "native sparse window reported incorrect physical pairs"
            )
        checked = open_h_pair.checked_radix_window(176, 10, 5, 96, window, 32)
        output = cast(tuple[object, ...], compact)[2]
        if type(output) is not bytes or checked != tuple(output):
            raise AssertionError("native sparse window failed its source checker")
        print(
            "SPARSE_WINDOW "
            + json.dumps({"compact_pairs": compact[5], "full_pairs": full[5]}),
            file=sys.stderr,
        )
    track_periodic = args[:1] == ["--track-periodic-radix"]
    if track_periodic:
        del args[0]
    track_packed = args[:1] == ["--track-packed-radix"]
    packed_code = None
    if track_packed:
        del args[0]
        from number_compiler.sequences.double_reverse.packed_radix_window import (
            packed_radix_window,
        )

        packed_code = packed_radix_window.__code__
    if args[:1] == ["--tamper-pi-source"]:
        del args[0]
        if module is None or not callable(pi_window):
            raise ValueError("native pi issuer is required for tamper control")

        original_pi: Callable[..., object] = pi_window

        def tampered(*fields: int) -> object:
            proposal = original_pi(*fields)
            if type(proposal) is not tuple:
                raise ValueError("native pi proposal missing")
            altered = list(cast(tuple[object, ...], proposal))
            if len(altered) != 10:
                raise ValueError("wrong pi response length")
            altered[7] = cast(int, altered[7]) + 1
            return tuple(altered)

        vars(module)["pi_radix_window"] = tampered
    local = getattr(module, "open_even_h_pair", None)
    floors = (
        certified_scaled_floor.__code__,
        vars(radix_window)["_root_decimal_floor"].__code__,
    )
    work = dict(floors=0, entries=0, pi_entries=0, real_entries=0, accepted=0, local=0)
    if track_packed:
        work["packed"] = 0
    if track_periodic:
        work["periodic_entries"] = 0

    def profile(frame: FrameType, event: str, value: object) -> None:
        if event == "call" and packed_code is not None and frame.f_code is packed_code:
            work["packed"] += 1
        elif event == "call" and frame.f_code in floors:
            work["floors"] += 1
        elif event == "c_call" and (
            value is window
            or value is pi_window
            or value is real_window
            or (track_periodic and value is periodic_window)
        ):
            work["entries"] += 1
            if track_periodic and value is periodic_window:
                work["periodic_entries"] += 1
            if value is pi_window:
                work["pi_entries"] += 1
            if value is real_window:
                work["real_entries"] += 1
        elif event == "c_call" and value is local:
            work["local"] += 1
        elif (
            event == "return"
            and frame.f_code
            in (
                open_h_pair.checked_radix_window.__code__,
                open_h_pair.checked_pi_radix_window.__code__,
                open_h_pair.checked_real_radix_window.__code__,
            )
            and value is not None
        ):
            work["accepted"] += 1

    sys.setprofile(profile)
    try:
        return run(args)
    finally:
        sys.setprofile(None)
        print("RADIX_WORK", json.dumps(work), file=sys.stderr)


def main() -> int:
    import number_compiler

    mode = sys.argv[1]
    native: Any = cast(
        Any,
        (
            None
            if mode.removesuffix("-source")
            in (
                "reflected",
                "pointed",
                "pointed-api",
                "c0-terminal",
                "certified-window",
                "rational-return",
            )
            else import_module("number_compiler.kernels._reverse_quotients")
        ),
    )
    source = mode.endswith("-source")
    if source:
        mode = mode.removesuffix("-source")
        from number_compiler.api.cli import main as run

        owned: frozenset[Path] = frozenset()
    else:
        dist = distribution("number-compiler")
        owned = installed_manifest(dist)
        assert_owned_module(owned, number_compiler)
        if native is not None:
            assert_owned_module(owned, native)
        (entry,) = dist.entry_points.select(
            group="console_scripts", name="number-compiler"
        )
        run = entry.load()
    args = sys.argv[2:]
    if mode in ("pointed", "pointed-api"):
        return profile_pointed_receiver(
            pointed_receiver_api if mode == "pointed-api" else run, args
        )
    if mode == "rational-return":
        from number_compiler.sequences.double_reverse import rational

        assert_owned_module(owned, rational)
        pair = rational.radix_repeating_pair.__code__
        advance = vars(rational)["_next"].__code__
        return_counts = dict(pairs=0, digits=0)

        def count_return(frame: FrameType, event: str, _value: object) -> None:
            if event == "call":
                if frame.f_code is pair:
                    return_counts["pairs"] += 1
                elif frame.f_code is advance:
                    return_counts["digits"] += 1

        sys.setprofile(count_return)
        try:
            return run(args)
        finally:
            sys.setprofile(None)
            print("RETURN_WORK", json.dumps(return_counts), file=sys.stderr)
    if mode == "certified-window":
        return certified_window_work(run, args, owned)
    if mode == "c0-terminal":
        return c0_terminal_work(run, args, owned)
    if mode == "cartier-suffix":
        from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
        from number_compiler.resources.ledger import ResourceLedger
        from number_compiler.resources.metric_keys import native_reverse as keys
        from number_compiler.sequences.double_reverse.temporal_carry_spacetime import (
            try_native_reflected_endpoint,
        )

        suffix_native = import_module("number_compiler.kernels._reflected_multiply")
        assert_owned_module(owned, suffix_native)
        ledger = ResourceLedger()
        scratch = ledger.register("installed-cartier", "scratch")
        arena = LedgerSLPArena(ledger, "installed-cartier", "source")
        try:
            root = arena.concat_many(
                (
                    arena.word((1, 7)),
                    arena.repeat(arena.word((4, 1, 5, 8)), 1024),
                    arena.word((8, 8)),
                )
            )
            endpoint = try_native_reflected_endpoint(arena, root, 512, 0, scratch)
            assert endpoint is not None
            print(
                json.dumps(
                    {
                        "value": "".join(map(str, arena.materialize(endpoint))),
                        "regions": ledger.counters[keys.NATIVE_CARTIER_REGIONS],
                        "bands": ledger.counters[keys.NATIVE_MACRO_BANDS],
                    }
                )
            )
        finally:
            arena.dispose()
            ledger.mark_disposed(scratch)
        assert ledger.nodes == ledger.entries == 0
        return 0
    if mode == "reflected":
        reflected_native: Any = import_module(
            "number_compiler.kernels._reflected_multiply"
        )
        if not source:
            assert_owned_module(owned, reflected_native)
        original = reflected_native.multiply
        spans: list[list[object]] = []

        def observe(word: str, ticks: int) -> object:
            spans.append([word, ticks])
            return original(word, ticks)

        reflected_native.multiply = observe
        try:
            return int(run(args))
        finally:
            print("NATIVE_SPANS", json.dumps(spans), file=sys.stderr)
    assert native is not None
    if mode in ("joint-task", "relative-task"):
        filename = (
            "native_joint4_fixture.py"
            if mode == "joint-task"
            else "native_relative_fixture.py"
        )
        spec = spec_from_file_location(
            "native_action_fixture", Path(__file__).with_name(filename)
        )
        assert spec is not None and spec.loader is not None
        module = module_from_spec(spec)
        spec.loader.exec_module(module)
        task = args[0]
        sys.argv = [sys.argv[0], *args[1:]]
        module.run_task(task)
        return 0
    if mode == "dense":
        reflected: Any = import_module("number_compiler.kernels._reflected_multiply")

        assert_owned_module(owned, reflected)
        work: list[tuple[int, ...]] = []
        macro_work: list[tuple[int, ...]] = []
        diagonal, diagonal_front = native.multiply, native.multiply_front_profiled
        diagonal_macro = native.multiply_macro_profiled
        reflected_step = reflected.multiply_profiled
        reflected_front = reflected.multiply_front_profiled
        reflected_macro = reflected.multiply_macro_profiled

        def diag(*values: object) -> object:
            result = diagonal(*values)
            work.append((result[1][3], 0, 0, 0, 0, 0))
            return result

        def refl(*values: object) -> object:
            result = reflected_step(*values)
            work.append((result[1], 0, 0, 0, 0, 0))
            return result

        def diag_front(*values: object) -> object:
            result = diagonal_front(*values)
            work.append((result[1][3], *result[2:]))
            return result

        def refl_front(*values: object) -> object:
            result = reflected_front(*values)
            work.append(tuple(result[1:]))
            return result

        def diag_macro(*values: object) -> object:
            result = diagonal_macro(*values)
            work.append((result[1][3], 0, 0, 0, 0, 0))
            macro_work.append(result[2])
            return result

        def refl_macro(*values: object) -> object:
            result = reflected_macro(*values)
            work.append((result[1], 0, 0, 0, 0, 0))
            macro_work.append(result[2])
            return result

        native.multiply, native.multiply_front_profiled = diag, diag_front
        native.multiply_macro_profiled = diag_macro
        reflected.multiply_profiled, reflected.multiply_front_profiled = (
            refl,
            refl_front,
        )
        reflected.multiply_macro_profiled = refl_macro
        try:
            return int(run(args))
        finally:
            print("DENSE_MACRO_WORK", json.dumps(macro_work), file=sys.stderr)
            print("DENSE_WORK", json.dumps(work), file=sys.stderr)
    if mode in ("q19", "wide"):
        targets = (
            (native.add_folded,)
            if mode == "q19"
            else tuple(
                fn
                for fn in (
                    native.multiply,
                    getattr(native, "multiply_macro_profiled", None),
                )
                if fn is not None
            )
        )
        calls: list[int] = []

        def profile(_frame: object, event: str, fn: object) -> None:
            if event == "c_call" and any(fn is target for target in targets):
                calls.append(1)

        sys.setprofile(profile)
        try:
            return int(run(args))
        finally:
            sys.setprofile(None)
            print(
                "NATIVE_ADD_CALLS" if mode == "q19" else "", len(calls), file=sys.stderr
            )
    if mode == "q19-cold-receipts":
        original = native.add_folded
        receipts: list[Any] = []

        def checked(*values: object) -> object:
            result = original(*values)
            receipts.append(result[2])
            return result

        native.add_folded = checked
        try:
            return int(run(args, shared_cache=False))
        finally:
            print("Q19_RECEIPTS", json.dumps(receipts), file=sys.stderr)
    if mode == "relative":
        from number_compiler.sequences.double_reverse.translated_source import (
            translated_power_tile,
        )

        target = native
        if args[0] == "2rev10":
            target = import_module("number_compiler.kernels._reflected_multiply")
            assert_owned_module(owned, target)
        originals = tuple(
            fn
            for fn in (
                target.multiply,
                getattr(target, "multiply_macro_profiled", None),
            )
            if fn is not None
        )
        hits: list[int] = []
        translated_tiles = 0

        def probe_relative(frame: FrameType, event: str, fn: object) -> None:
            nonlocal translated_tiles
            if event == "c_call" and any(fn is original for original in originals):
                hits.append(1)
            elif (
                event == "return"
                and frame.f_code is translated_power_tile.__code__
                and fn is not None
            ):
                translated_tiles += 1

        sys.setprofile(probe_relative)
        try:
            return int(run(args))
        finally:
            sys.setprofile(None)
            print("TRANSLATED_TILES", translated_tiles, file=sys.stderr)
            print("NATIVE_C_CALLS", len(hits), file=sys.stderr)
    if mode == "five":
        original = native.multiply
        original_macro = getattr(native, "multiply_macro_profiled", None)
        five_hits: list[int] = []

        def measured(*values: object) -> object:
            result = original(*values)
            print("NATIVE_WORK", json.dumps(result[1]), file=sys.stderr)
            return result

        def measured_macro(*values: object) -> object:
            assert original_macro is not None
            result = original_macro(*values)
            print("NATIVE_WORK", json.dumps(result[1]), file=sys.stderr)
            return result

        def probe(_frame: object, event: str, fn: object) -> None:
            if event == "c_call" and (
                fn is original or (original_macro is not None and fn is original_macro)
            ):
                five_hits.append(1)

        native.multiply = measured
        if original_macro is not None:
            native.multiply_macro_profiled = measured_macro
        sys.setprofile(probe)
        try:
            return int(run(args))
        finally:
            sys.setprofile(None)
            print("NATIVE_C_CALLS", len(five_hits), file=sys.stderr)
    if mode == "q19-bank":
        name = (
            "add_folded_joint4"
            if os.environ.get("NUMBER_COMPILER_ENABLE_Q19_JOINT4") == "1"
            else "add_folded"
        )
        original = getattr(native, name)
        bank_calls: list[Any] = []

        def observed(*values: object) -> object:
            result = original(*values)
            bank_calls.append(result[2][15:26])
            return result

        setattr(native, name, observed)
        try:
            return int(run(args))
        finally:
            print("BANK", repr(bank_calls), file=sys.stderr)
    if mode == "joint-cold":
        original = native.add_folded_joint4
        joint_calls: list[Any] = []

        def joint(*values: object) -> object:
            result = original(*values)
            joint_calls.append(result[2])
            return result

        native.add_folded_joint4 = joint
        try:
            return int(run(args, shared_cache=False))
        finally:
            print(
                "JOINT_CALLS",
                len(joint_calls),
                sum(x[7] for x in joint_calls),
                sum(x[8] for x in joint_calls),
                file=sys.stderr,
            )
            print(
                "PROBES",
                sum(x[9] for x in joint_calls),
                "TWO_BIRTHS",
                sum(x[13] for x in joint_calls),
                "ONE_BIRTH",
                sum(x[14] for x in joint_calls),
                file=sys.stderr,
            )
    raise ValueError(f"unknown native CLI fixture: {mode}")


if __name__ == "__main__":
    raise SystemExit(main())
