"""Opt-in solver audit of bounded 2rev10 collar and projected return records."""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from importlib import import_module
from math import gcd
from pathlib import Path
from typing import Literal, Protocol, cast

from devtools.experiments.double_reverse.double_reverse_collar_record import (
    admit_collar,
)
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    PHYSICAL_GROWTH_CYCLES,
    advance_residue_clock,
)
from number_compiler.sequences.double_reverse.temporal_laurent_return import (
    MODULUS,
    LaurentAccumulatorReturn,
    source_laurent_accumulator_packet,
)

_TIMEOUT_LIMIT_MS = 5_000
_RESIDUE_SEEDS = frozenset({1, 168, 196})
# All even mod-198 x lanes return after 30 macro applications.
_EVEN_X_RETURN = 30


class MiterRefused(ValueError):
    """The selected audit has no usable result."""


class _IntegerValue(Protocol):
    def as_long(self) -> int: ...


class _Model(Protocol):
    def eval(self, expression: object, *, model_completion: bool) -> _IntegerValue: ...


class _Solver(Protocol):
    def set(self, *, timeout: int) -> None: ...
    def from_string(self, formula: str) -> None: ...
    def check(self) -> object: ...
    def reason_unknown(self) -> str: ...
    def model(self) -> _Model: ...


class _Backend(Protocol):
    Z3Exception: type[Exception]

    def Solver(self) -> _Solver: ...
    def Int(self, name: str) -> object: ...


def _load_backend() -> _Backend:
    try:
        module = import_module("z3")
    except (ImportError, OSError) as error:
        raise MiterRefused(
            "optional Z3 backend unavailable in this interpreter"
        ) from error
    if not all(hasattr(module, name) for name in ("Solver", "Int", "Z3Exception")):
        raise MiterRefused(
            "optional Z3 backend does not expose the required solver API"
        )
    return cast(_Backend, module)


def _solve(
    backend: _Backend, variables: tuple[str, ...], mismatch: str, timeout_ms: int
) -> tuple[int, ...] | None:
    """Check one mismatch. A model is only a candidate witness until replayed."""
    if not 1 <= timeout_ms <= _TIMEOUT_LIMIT_MS:
        raise MiterRefused("solver timeout is outside the audit limit")
    declarations = "\n".join(f"(declare-const {name} Int)" for name in variables)
    try:
        solver = backend.Solver()
        solver.set(timeout=timeout_ms)
        solver.from_string(f"{declarations}\n(assert {mismatch})")
        verdict = str(solver.check())
        if verdict == "unsat":
            return None
        if verdict != "sat":
            raise MiterRefused(
                f"solver did not decide the audit: {solver.reason_unknown()}"
            )
        model = solver.model()
        return tuple(
            model.eval(backend.Int(name), model_completion=True).as_long()
            for name in variables
        )
    except backend.Z3Exception as error:
        raise MiterRefused(f"solver could not run the audit: {error}") from error


def _logic(operator: Literal["and", "or"], terms: list[str]) -> str:
    if not terms:
        raise MiterRefused("empty miter clause")
    return terms[0] if len(terms) == 1 else f"({operator} {' '.join(terms)})"


def _membership(words: list[str]) -> str:
    return _logic(
        "or",
        [
            _logic("and", [f"(= d{i} {digit})" for i, digit in enumerate(word)])
            for word in words
        ],
    )


def audit_collar(
    seed: int,
    anchor: int,
    timeout_ms: int,
    *,
    record: Path | None = None,
    poison: bool = False,
) -> dict[str, object]:
    admission = admit_collar(seed, anchor, record)
    collar = admission.record
    entry = collar["entry_support"]
    image = [list(words) for words in collar["two_return_image"]]
    if poison:
        # Alter a copy after admission to exercise the counterexample route.
        suffix = image[0][0][1:]
        image[0].append(
            next(
                f"{digit}{suffix}"
                for digit in range(10)
                if f"{digit}{suffix}" not in entry[0]
            )
        )
    clauses = [
        f"(and (= slot {slot}) {_membership(after)} (not {_membership(before)}))"
        for slot, (before, after) in enumerate(zip(entry, image, strict=True))
    ]
    witness = _solve(
        _load_backend(), ("slot", "d0", "d1", "d2"), _logic("or", clauses), timeout_ms
    )
    result: dict[str, object] = {
        "scope": "cut-415 ordered digit-and-carry collar image inclusion",
        "seed": seed,
        "anchor": anchor,
        "width": collar["width"],
        "record_sha256": admission.digest,
        "source_sha256": collar["source_sha256"],
        "physical_ticks_per_block": 4,
        "entry_blocks": collar["entry_blocks"],
        "lower_blocks": collar["lower_blocks"],
        "return_blocks": collar["return_blocks"],
        "divisor_witnesses": collar["divisor_witnesses"],
        "synthetic_control": poison,
        "independent_proof_verified": False,
    }
    if witness is None:
        if poison:
            raise MiterRefused("the poisoned support was not detected")
        return {**result, "status": "solver-checked", "solver_result": "unsat"}
    slot, *digits = witness
    if not 0 <= slot < len(entry):
        raise MiterRefused("model selected a slot outside the collar")
    word = "".join(map(str, digits[: len(image[slot][0])]))
    if word not in image[slot] or word in entry[slot]:
        raise MiterRefused("solver counterexample failed direct membership replay")
    return {
        **result,
        "status": "counterexample",
        "solver_result": "sat",
        "witness": {
            "slot": slot,
            "word": word,
            "in_two_return_image": True,
            "in_entry_support": False,
        },
    }


def _state(values: tuple[int, ...]) -> tuple[int, int, int]:
    x, a, b = values
    if not all(0 <= value < MODULUS for value in (x, a, b)):
        raise MiterRefused("projected state lies outside mod 198")
    return x, a, b


def _literal(x: int, a: int, b: int, growth: int, steps: int) -> tuple[int, int, int]:
    alpha = 100 if growth else 82
    for _ in range(steps):
        x, a, b = (
            (160 * x) % MODULUS,
            (a + alpha * x + 99) % MODULUS,
            (b + (159 - alpha) * x + 99) % MODULUS,
        )
    return x, a, b


def _replay(
    state: tuple[int, int, int], growth: int, macros: int
) -> tuple[int, int, int]:
    """Replay a model without using the powered action or an astronomical loop."""
    x, a, b = state
    repeats, tail = divmod(macros, _EVEN_X_RETURN)
    if repeats:
        base, da, db = _literal(x, 0, 0, growth, _EVEN_X_RETURN)
        if base != x:
            raise MiterRefused("model does not admit the independent replay clock")
        a, b = (a + repeats * da) % MODULUS, (b + repeats * db) % MODULUS
    return _literal(x, a, b, growth, tail)


def _projected_mismatch(action: LaurentAccumulatorReturn) -> str:
    return (
        f"(or (not (= x (mod (* {action.multiplier} x) {MODULUS}))) "
        f"(not (= a (mod (+ a (* {action.a_coefficient} x) {action.constant}) {MODULUS}))) "
        f"(not (= b (mod (+ b (* {action.b_coefficient} x) {action.constant}) {MODULUS}))))"
    )


def audit_projection(seed: int, multiple: int, timeout_ms: int) -> dict[str, object]:
    if type(seed) is not int or seed not in _RESIDUE_SEEDS:
        raise MiterRefused("no reviewed mod-198 audit for this seed")
    if type(multiple) is not int or multiple < 1 or multiple.bit_length() > 4096:
        raise MiterRefused("period multiple is outside the audit bit budget")
    # Use the actual issuer, with the independent normalization checks it owns.
    with DoubleReverseTerm(seed, 512) as term:
        prefix, source_action = term.temporal_residue_quotient()
        packet = source_laurent_accumulator_packet(term, prefix, source_action)
    raw_state: object = packet.get("anchor_state_mod198")
    period_packet = string_keyed_mapping(packet.get("primitive_period"))
    period = period_packet.get("primitive_joint_macros") if period_packet else None
    growth = packet.get("first_mirrored_growth")
    anchor = packet.get("normalization_anchor_generation")
    width = packet.get("anchor_width")
    phase = source_action.phase
    expected_x = source_action.source_mod198
    expected_width = source_action.width_in
    if prefix % 2:
        expected_width += PHYSICAL_GROWTH_CYCLES[phase][0]
        phase, _, expected_x = advance_residue_clock(
            phase, source_action.width_in % 2, expected_x, MODULUS
        )
    if (
        packet.get("status") != "available"
        or not is_object_list(raw_state)
        or len(raw_state) != 3
        or any(type(value) is not int for value in raw_state)
        or type(period) is not int
        or not 1 < period <= MODULUS
        or type(growth) is not int
        or growth != PHYSICAL_GROWTH_CYCLES[phase][0]
        or type(anchor) is not int
        or anchor != prefix + prefix % 2
        or type(width) is not int
        or width != expected_width
        or packet.get("anchor_phase") != phase
    ):
        raise MiterRefused("source did not issue an admitted projected return")
    state = _state(tuple(cast(int, value) for value in raw_state))
    x, a, b = state
    if x != expected_x or x % 2 or (a + b - x) % MODULUS:
        raise MiterRefused("source does not satisfy the even mod-198 guard")
    if _replay(state, growth, period) != state:
        raise MiterRefused("the issued period did not pass independent anchor replay")
    divisor = gcd(x, MODULUS)
    ranges = [f"(and (<= 0 {v}) (< {v} {MODULUS}))" for v in ("x", "a", "b")]
    guard = _logic("and", [*ranges, f"(= (mod x {divisor}) 0)"])
    backend = _load_backend()
    variables = ("x", "a", "b")
    generator = LaurentAccumulatorReturn.generator(growth)
    base: dict[str, object] = {
        "scope": "source-issued mod-198 accumulator projection",
        "seed": seed,
        "anchor": anchor,
        "anchor_width": width,
        "anchor_state": state,
        "first_mirrored_growth": growth,
        "guard_x_multiple": divisor,
        "physical_ticks_per_macro": 4,
        "primitive_macros": period,
        "period_multiple": multiple,
        "independent_proof_verified": False,
    }
    for macros in dict.fromkeys((1, period, period * multiple)):
        mismatch = (
            f"(not (= (mod (mod (* {generator.multiplier} x) {MODULUS}) {divisor}) 0))"
            if macros == 1
            else _projected_mismatch(generator.power(macros))
        )
        witness = _solve(backend, variables, f"(and {guard} {mismatch})", timeout_ms)
        if witness is not None:
            candidate = _state(witness)
            endpoint = _replay(candidate, growth, macros)
            if candidate[0] % divisor or (
                endpoint[0] % divisor == 0 if macros == 1 else candidate == endpoint
            ):
                raise MiterRefused(
                    "projected counterexample failed independent arithmetic replay"
                )
            return {
                **base,
                "status": "counterexample",
                "solver_result": "sat",
                "witness": {
                    "macros": macros,
                    "start": candidate,
                    "end": endpoint,
                },
            }
    proper = [lag for lag in range(1, period) if period % lag == 0]
    maximal = [
        lag
        for lag in proper
        if not any(other > lag and other % lag == 0 for other in proper)
    ]
    anchor_guard = f"(and {guard} (= x {x}) (= a {a}) (= b {b}))"
    exclusions: list[dict[str, object]] = []
    for lag in maximal:
        mismatch = _projected_mismatch(generator.power(lag))
        witness = _solve(
            backend, variables, f"(and {anchor_guard} {mismatch})", timeout_ms
        )
        endpoint = _replay(state, growth, lag)
        if witness != state or endpoint == state:
            raise MiterRefused(f"proper divisor {lag} lacks a replayable mismatch")
        exclusions.append({"macros": lag, "start": state, "end": endpoint})
    return {
        **base,
        "status": "solver-checked",
        "solver_result": "unsat",
        "divisor_witnesses": exclusions,
    }


@dataclass(slots=True)
class _Arguments(argparse.Namespace):
    mode: str = ""
    seed: int = 0
    anchor: int = 0
    record: Path | None = None
    poison_support: bool = False
    multiple: int = 1
    timeout_ms: int = 3_000


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_subparsers(dest="mode", required=True)
    cut = modes.add_parser("cut415", allow_abbrev=False)
    cut.add_argument("--anchor", type=int, required=True)
    cut.add_argument("--record", type=Path)
    cut.add_argument("--poison-support", action="store_true")
    projected = modes.add_parser("projected", allow_abbrev=False)
    projected.add_argument("--multiple", type=int, default=1)
    for mode in (cut, projected):
        mode.add_argument("--seed", type=int, required=True)
        mode.add_argument("--timeout-ms", type=int, default=3_000)
    args = _Arguments()
    parser.parse_args(argv, namespace=args)
    try:
        if not 1 <= args.timeout_ms <= _TIMEOUT_LIMIT_MS:
            raise MiterRefused("solver timeout is outside the audit limit")
        if args.mode == "cut415":
            report = audit_collar(
                args.seed,
                args.anchor,
                args.timeout_ms,
                record=args.record,
                poison=args.poison_support,
            )
        else:
            report = audit_projection(args.seed, args.multiple, args.timeout_ms)
    except (OSError, RuntimeError, TypeError, ValueError) as error:
        print(json.dumps({"status": "refused", "reason": str(error)}))
        return 2
    print(json.dumps(report))
    return int(report["status"] != "solver-checked")


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))
