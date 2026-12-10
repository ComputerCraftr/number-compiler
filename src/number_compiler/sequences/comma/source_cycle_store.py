"""Admission and decoding of the checked source-cycle release."""

from __future__ import annotations

from collections.abc import Callable, Generator, Mapping
from contextlib import contextmanager
from dataclasses import dataclass
from hashlib import sha256
from importlib.resources import files
from itertools import pairwise
from threading import RLock
from types import MappingProxyType
from typing import TYPE_CHECKING, Final, cast

from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    require_integer,
)
from number_compiler.resources.ledger import (
    ResourceLedger,
)
from number_compiler.sequences.comma.artifact_json import (
    MAX_CANDIDATE_BYTES,
    canonical_json_bytes,
    decode_future_candidate_json,
    preflight_future_candidate,
)
from number_compiler.sequences.comma.cycle_entry_readout import (
    CycleEntryCut,
    ScaledEntryOffset,
    source_cycle_entry_cut,
)
from number_compiler.sequences.comma.indexed_source_cycle import (
    IndexedSourceCycle as IndexedSourceCycle,
)
from number_compiler.sequences.comma.kernel_admission import (
    KERNEL_RELEASE_SCOPE,
    KernelInstanceAdmission,
    valid_artifact_digest,
)
from number_compiler.sequences.comma.rational_entry_readout import (
    RationalEntryCut,
)
from number_compiler.sequences.comma.source_cycle_candidate import (
    SourceCycleCandidate,
    parse_source_cycle_candidate,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    DescriptorStep,
    Position,
    RoundRecipeCandidate,
    SourceStopObservation,
    Visit,
    parse_compact_round_recipes,
    source20_cycle_nth_program_candidate,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    DecimalSourceCut,
    PhysicalFragment,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.compressed_index_source import (
        GrammarIndexQuery,
    )
    from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock
    from number_compiler.sequences.comma.grammar_entry_issuer import GrammarEntryCut
    from number_compiler.sequences.comma.source_sector_candidate import SignedSourceCut
    from number_compiler.sequences.comma.weighted_index_locator import WeightedClock

SOURCE_CYCLE_ASSET: Final = "kernels/comma_source_cycle_v4.json"
SOURCE_CYCLE_SESSION: Final = "Comma_Source_Cycle_Release"
SOURCE_CYCLE_THEOREM: Final = (
    "Comma_Source_Cycle_Release.comma_source_cycle_release_checked"
)
SOURCE_CYCLE_CONTRACT: Final[str] = "comma-source-cycle-release-v4"
SOURCE_CYCLE_CLAIMS: Final = frozenset(
    {
        "authenticated-source-cycle-and-ordered-choices",
        "global-decimal-roots-have-infinite-path-iff-20",
        "all-source20-infinite-paths-agree-at-every-index",
        "positive-infinite-start-is-at-least-20",
        "source20-first-child-19999999999-at-path-index-412987859",
        "exact-source-first-hit-and-elapsed-steps",
        "checked-integer-programs-and-exact-prefix-cuts",
    }
)
_SOURCE_CYCLE_SHA256: Final = (
    "3729d457bd0e07952f1bee8d5366bb21bbcc33560b224f71f075445fac4722dc"
)
_CYCLE_RELEASES: Final[Mapping[str, KernelInstanceAdmission]] = MappingProxyType(
    {
        _SOURCE_CYCLE_SHA256: KernelInstanceAdmission(
            artifact_sha256=_SOURCE_CYCLE_SHA256,
            instance_id=SOURCE_CYCLE_SESSION,
            theorem_id=SOURCE_CYCLE_THEOREM,
            contract_id=SOURCE_CYCLE_CONTRACT,
            claims=SOURCE_CYCLE_CLAIMS,
            scope=KERNEL_RELEASE_SCOPE,
        )
    }
)
_SMALL_PREFIX_EDGES = 1939
_PREFIX_SCHEMA: Final[str] = "comma-source20-prefix-v1"
_PRELUDE_OFFSETS = (3, 68, 79, 90, 27, 47)
SOURCE_PERIOD = 924
WorkCharger = Callable[[int], None]
Round = tuple[DescriptorStep, ...]
CycleKey = tuple[str, int, int]


@dataclass(frozen=True, slots=True)
class _PrefixSector:
    source: int
    duration: int
    target: int
    leading: int
    width: int
    period: int
    displacements: tuple[int, ...]

    def at(self, offset: int) -> int:
        cycles, residue = divmod(offset, self.width)
        return self.source + cycles * self.period + self.displacements[residue]


@dataclass(frozen=True, slots=True)
class PrefixProgram:
    startup: tuple[int, ...]
    sectors: tuple[_PrefixSector, ...]

    def cut(
        self,
        index: int,
        charge_work: WorkCharger,
        charge_bits: WorkCharger,
        visit: Visit | None = None,
    ) -> int:
        startup_steps = min(index, len(self.startup) - 1)
        if visit is not None and startup_steps:
            visit(None, startup_steps)
        if index < len(self.startup):
            return self.startup[index]
        remaining = index - (len(self.startup) - 1)
        for row in self.sectors:
            charge_work(1)
            charge_bits(row.source.bit_length() + remaining.bit_length() + 16)
            if visit is not None:
                interior = min(remaining, row.duration - 1)
                if interior:
                    visit(PhysicalFragment(row.source, row.leading, interior), interior)
                if remaining >= row.duration:
                    visit(None, 1)
            if remaining <= row.duration:
                return row.target if remaining == row.duration else row.at(remaining)
            remaining -= row.duration
        raise ValueError("source20 prefix cut exceeds its checked endpoint")


@dataclass(frozen=True, slots=True)
class SourceCycleRelease:
    """Immutable arithmetic data proven for the single selected source cycle."""

    cycle: SourceCycleCandidate
    recipes: RoundRecipeCandidate
    descriptors: Mapping[CycleKey, tuple[Round, ...]]
    prelude: tuple[Round, ...]
    prefix: PrefixProgram
    artifact_sha256: str

    def nth(
        self,
        index: int,
        *,
        charge_work: WorkCharger,
        charge_bits: WorkCharger,
        visit: Visit | None = None,
        observe_stop: Callable[[SourceStopObservation], None] | None = None,
    ) -> int:
        index = require_integer(index, "source20 literal index", 0)
        if not callable(charge_work) or not callable(charge_bits):
            raise TypeError("source-cycle query requires resource chargers")
        return source20_cycle_nth_program_candidate(
            self.cycle,
            self.descriptors,
            self.recipes.programs,
            self.prelude,
            index,
            charge_work=charge_work,
            charge_bits=charge_bits,
            visit=visit,
            observe_stop=observe_stop,
            prefix_cut=lambda offset, visitor: self.prefix.cut(
                offset, charge_work, charge_bits, visitor
            ),
        )


def registered_source_cycle_release() -> KernelInstanceAdmission | None:
    """Return the unique native approval without reading a package asset."""
    if type(_CYCLE_RELEASES) is not MappingProxyType:
        raise PermissionError("source-cycle release registry is not immutable")
    if not _CYCLE_RELEASES:
        return None
    if len(_CYCLE_RELEASES) != 1:
        raise PermissionError("source-cycle registry must contain one release")
    digest, admission = next(iter(_CYCLE_RELEASES.items()))
    if (
        type(admission) is not KernelInstanceAdmission
        or not valid_artifact_digest(digest)
        or type(admission.artifact_sha256) is not str
        or admission.artifact_sha256 != digest
        or type(admission.instance_id) is not str
        or admission.instance_id != SOURCE_CYCLE_SESSION
        or type(admission.theorem_id) is not str
        or admission.theorem_id != SOURCE_CYCLE_THEOREM
        or type(admission.contract_id) is not str
        or admission.contract_id != SOURCE_CYCLE_CONTRACT
        or type(admission.scope) is not str
        or admission.scope != KERNEL_RELEASE_SCOPE
        or type(admission.claims) is not frozenset
        or any(type(claim) is not str for claim in admission.claims)
        or admission.claims != SOURCE_CYCLE_CLAIMS
    ):
        raise PermissionError(
            "source-cycle registry contains an invalid native approval"
        )
    return admission


def _record(value: object, fields: set[str], message: str) -> dict[str, object]:
    if type(value) is not dict:
        raise ValueError(message)
    record = cast(dict[str, object], value)
    if set(record) != fields:
        raise ValueError(message)
    return record


def parse_source20_prefix(value: object) -> PrefixProgram:
    record = _record(value, {"schema", "startup", "rows"}, "invalid source20 prefix")
    if record["schema"] != _PREFIX_SCHEMA:
        raise ValueError("unsupported source20 prefix schema")
    initial = record["startup"]
    if (
        not is_object_list(initial)
        or any(type(item) is not int for item in initial)
        or initial != [20, 22, 46, 107]
    ):
        raise ValueError("source20 startup differs from its checked path")
    raw_rows = record["rows"]
    if not is_object_list(raw_rows) or len(raw_rows) != 27:
        raise ValueError("source20 prefix must contain 27 ordered sectors")
    sectors: list[_PrefixSector] = []
    expected_source = 107
    elapsed = len(initial) - 1
    fields = {
        "source",
        "duration",
        "target",
        "leading",
        "scale",
        "cycle_length",
        "period",
        "displacements",
    }
    for raw in raw_rows:
        row = _record(raw, fields, "invalid source20 prefix sector")
        source = require_integer(row["source"], "source20 sector source", 107, 100003)
        duration = require_integer(
            row["duration"], "source20 sector duration", 1, _SMALL_PREFIX_EDGES
        )
        target = require_integer(
            row["target"], "source20 sector target", source + 1, 100003
        )
        leading = require_integer(row["leading"], "source20 sector leading digit", 1, 9)
        scale = require_integer(row["scale"], "source20 sector scale", 2, 4)
        width = require_integer(
            row["cycle_length"], "source20 sector cycle length", 1, 10
        )
        period = require_integer(row["period"], "source20 sector period", 1, 990)
        raw_displacements = row["displacements"]
        if not is_object_list(raw_displacements) or len(raw_displacements) != width:
            raise ValueError("source20 sector displacement table has the wrong length")
        displacements = tuple(
            require_integer(item, "source20 sector displacement", 0, period - 1)
            for item in raw_displacements
        )
        if source != expected_source or displacements[0] != 0 or period % 10:
            raise ValueError("source20 sector chain or period is invalid")
        if any(left >= right for left, right in pairwise(displacements)):
            raise ValueError("source20 sector displacements do not increase")
        program = _PrefixSector(
            source, duration, target, leading, width, period, displacements
        )
        upper = (leading + 1) * 10**scale
        last = program.at(duration - 1)
        next_leading = leading + 1 if leading < 9 else 1
        if (
            not leading * 10**scale <= source <= last < upper <= target
            or target != last + 10 * (last % 10) + next_leading
        ):
            raise ValueError("source20 sector has a different checked crossing")
        sectors.append(program)
        expected_source = target
        elapsed += duration
    if expected_source != 100003 or elapsed != _SMALL_PREFIX_EDGES:
        raise ValueError("source20 prefix has a different endpoint or duration")
    return PrefixProgram(tuple(cast(list[int], initial)), tuple(sectors))


def _round_sequence(
    recipes: RoundRecipeCandidate,
    used: set[tuple[int, Position]],
    phase: int,
    source: Position,
    crossings: int,
) -> tuple[Round, ...]:
    result: list[Round] = []
    for index in range(crossings + 1):
        key = (phase, source)
        recipe = recipes.rounds.get(key)
        if not recipe:
            raise ValueError("source-cycle release is missing a checked round recipe")
        used.add(key)
        result.append(recipe)
        terminal = recipe[-1]
        if index == crossings:
            if terminal.action != "Stop":
                raise ValueError("source-cycle release did not reach its checked stop")
        else:
            next_chart = terminal.successor
            if (
                terminal.action != "Cross"
                or next_chart is None
                or next_chart[:3] != ("Entry", 1, 1)
            ):
                raise ValueError("source-cycle release has a different crossing")
            phase = (phase + 1) % SOURCE_PERIOD
            source = ("Entry", 1, 0, next_chart[3])
    return tuple(result)


def decode_source_cycle_release(
    payload: bytes, artifact_sha256: str, *, charge_work: WorkCharger
) -> SourceCycleRelease:
    """Read only exact canonical bytes for the expected native release digest."""
    if type(payload) is not bytes:
        raise TypeError("source-cycle release must use immutable bytes")
    if len(payload) > MAX_CANDIDATE_BYTES:
        raise ValueError("source-cycle release exceeds the bounded input size")
    if not valid_artifact_digest(artifact_sha256):
        raise PermissionError("source-cycle release requires a native artifact digest")
    charge_work(max(1, (len(payload) + 65535) // 65536))
    if sha256(payload).hexdigest() != artifact_sha256:
        raise PermissionError(
            "source-cycle release digest differs from native approval"
        )
    data = preflight_future_candidate(
        decode_future_candidate_json(payload), charge_work=charge_work
    )
    if (
        tuple(data) != ("schema", "cycle", "recipes", "prefix")
        or data["schema"] != SOURCE_CYCLE_CONTRACT
        or canonical_json_bytes(data, sort_keys=False) != payload
    ):
        raise ValueError("source-cycle release envelope differs from native encoding")
    cycle_table = _record(
        data["cycle"], {"schema", "origin", "rows"}, "invalid ordered cycle table"
    )
    recipe_table = _record(
        data["recipes"], {"schema", "rounds"}, "invalid checked round table"
    )
    cycle = parse_source_cycle_candidate(
        canonical_json_bytes(cycle_table, sort_keys=False)
    )
    recipes = parse_compact_round_recipes(recipe_table)
    prefix = parse_source20_prefix(data["prefix"])
    used: set[tuple[int, Position]] = set()
    prelude = _round_sequence(recipes, used, 5, ("Entry", 1, 0, 3), 5)
    if any(
        recipe[0].source != ("Entry", 1, 0, offset)
        for recipe, offset in zip(prelude, _PRELUDE_OFFSETS, strict=True)
    ):
        raise ValueError("source20 prelude does not follow the exact source entries")
    descriptors: dict[CycleKey, tuple[Round, ...]] = {}
    for row in cycle.rows:
        if row.kind == "N":
            source: Position = ("Near", row.digit - 1, 0, 1)
        else:
            source = ("Entry", row.digit, 0, 0)
        descriptors[row.key] = _round_sequence(
            recipes, used, row.phase, source, row.crossings
        )
    if used != set(recipes.rounds):
        raise ValueError("source-cycle release includes unreachable round recipes")
    return SourceCycleRelease(
        cycle, recipes, MappingProxyType(descriptors), prelude, prefix, artifact_sha256
    )


def load_registered_source_cycle(*, charge_work: WorkCharger) -> SourceCycleRelease:
    """Open the packaged cycle only after resolving the exact native approval."""
    admission = registered_source_cycle_release()
    if admission is None:
        raise PermissionError("no kernel-admitted source-cycle release is registered")
    asset = files("number_compiler").joinpath(SOURCE_CYCLE_ASSET)
    try:
        with asset.open("rb") as reader:
            payload = reader.read(MAX_CANDIDATE_BYTES + 1)
    except OSError as exc:
        raise PermissionError(
            "the registered source-cycle artifact is missing"
        ) from exc
    compiled = decode_source_cycle_release(
        payload, admission.artifact_sha256, charge_work=charge_work
    )
    if registered_source_cycle_release() != admission:
        raise PermissionError("source-cycle approval changed during admission")
    return compiled


@dataclass(frozen=True, slots=True)
class SourceCycleLease:
    """An installed query handle revoked with its ledger-owned store."""

    _store: SourceCycleStore

    def require_active(self) -> None:
        self._store.require_lease(self)

    @contextmanager
    def checked_index(self) -> Generator[IndexedSourceCycle, None, None]:
        """Hold the store lock around one source-qualified operation."""
        with self._store.checked_index(self) as index:
            yield index

    def branch(
        self, index: int, *, charge_work: WorkCharger, charge_bits: WorkCharger
    ) -> int:
        return self._store.branch_lease(
            self, index, charge_work=charge_work, charge_bits=charge_bits
        )

    def nth(
        self,
        index: int,
        *,
        charge_work: WorkCharger,
        charge_bits: WorkCharger,
        visit: Visit | None = None,
        observe_stop: Callable[[SourceStopObservation], None] | None = None,
    ) -> int:
        result = self._store.evaluate_lease(
            self,
            index,
            charge_work=charge_work,
            charge_bits=charge_bits,
            spatial=False,
            visit=visit,
            observe_stop=observe_stop,
        ).value()
        self.require_active()
        return result

    def decimal_cut(
        self, index: int, *, charge_work: WorkCharger, charge_bits: WorkCharger
    ) -> DecimalSourceCut:
        return self._store.evaluate_lease(
            self,
            index,
            charge_work=charge_work,
            charge_bits=charge_bits,
            spatial=True,
        )

    def rational_cut(
        self, index: int, *, charge_work: WorkCharger, charge_bits: WorkCharger
    ) -> RationalEntryCut | None:
        return self._store.rational_cut_lease(
            self, index, charge_work=charge_work, charge_bits=charge_bits
        )

    def require_weighted_clock(self) -> WeightedClock | CRTWeightedClock:
        """Validate the published weighted source before a grammar read."""
        with self.checked_index() as source:
            return source.require_weighted_clock()

    def grammar_cut(
        self,
        query: GrammarIndexQuery,
        *,
        charge_work: WorkCharger,
        charge_bits: WorkCharger,
    ) -> GrammarEntryCut | SignedSourceCut:
        return self._store.grammar_cut_lease(
            self,
            query,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )

    def cycle_entry_cut(
        self,
        cycles: int,
        offset: ScaledEntryOffset,
        *,
        charge_work: WorkCharger,
        charge_bits: WorkCharger,
    ) -> CycleEntryCut | None:
        return source_cycle_entry_cut(
            self, cycles, offset, charge_work=charge_work, charge_bits=charge_bits
        )


class SourceCycleStore:
    """Retain one approved snapshot under the query's resource ledger."""

    def __init__(self, ledger: ResourceLedger, *, shared_cache: bool = True) -> None:
        self.ledger = ledger
        self._shared_cache = shared_cache
        self._lock = RLock()
        self._closed = False
        self._loading = False
        self._artifact: IndexedSourceCycle | None = None
        self._lease: SourceCycleLease | None = None

    def _require(self, lease: SourceCycleLease) -> IndexedSourceCycle:
        artifact = self._artifact
        if self._closed or lease is not self._lease or artifact is None:
            raise PermissionError("source-cycle lease is no longer active")
        admission = registered_source_cycle_release()
        if admission is None or admission.artifact_sha256 != artifact.artifact_sha256:
            raise PermissionError("source-cycle lease lost its native approval")
        artifact.require_active()
        return artifact

    @contextmanager
    def checked_index(
        self, lease: SourceCycleLease
    ) -> Generator[IndexedSourceCycle, None, None]:
        """Protect the already-admitted indexed source for this lease."""
        with self._lock:
            yield self._require(lease)

    def require_lease(self, lease: SourceCycleLease) -> None:
        with self._lock:
            self._require(lease)

    def branch_lease(
        self,
        lease: SourceCycleLease,
        index: int,
        *,
        charge_work: WorkCharger,
        charge_bits: WorkCharger,
    ) -> int:
        with self._lock:
            result = self._require(lease).branch(
                index, charge_work=charge_work, charge_bits=charge_bits
            )
            self._require(lease)
            return result

    def evaluate_lease(
        self,
        lease: SourceCycleLease,
        index: int,
        *,
        charge_work: WorkCharger,
        charge_bits: WorkCharger,
        spatial: bool,
        visit: Visit | None = None,
        observe_stop: Callable[[SourceStopObservation], None] | None = None,
    ) -> DecimalSourceCut:
        with self._lock:
            result = self._require(lease).select_cut(
                index,
                charge_work=charge_work,
                charge_bits=charge_bits,
                spatial=spatial,
                visit=visit,
                observe_stop=observe_stop,
            )
            self._require(lease)
            return result

    def grammar_cut_lease(
        self,
        lease: SourceCycleLease,
        query: GrammarIndexQuery,
        *,
        charge_work: WorkCharger,
        charge_bits: WorkCharger,
    ) -> GrammarEntryCut | SignedSourceCut:
        with self._lock:
            result = self._require(lease).select_grammar_cut(
                lease,
                query,
                charge_work=charge_work,
                charge_bits=charge_bits,
            )
            self._require(lease)
            return result

    def rational_cut_lease(
        self,
        lease: SourceCycleLease,
        index: int,
        *,
        charge_work: WorkCharger,
        charge_bits: WorkCharger,
    ) -> RationalEntryCut | None:
        with self._lock:
            result = self._require(lease).select_rational_cut(
                index, charge_work=charge_work, charge_bits=charge_bits
            )
            self._require(lease)
            return result

    def load_registered(self, *, charge_work: WorkCharger) -> SourceCycleLease:
        with self._lock:
            if self._closed:
                raise RuntimeError("source-cycle store is closed")
            if self._lease is not None:
                self._require(self._lease)
                return self._lease
            if self._loading:
                raise RuntimeError("reentrant source-cycle admission")
            admission = registered_source_cycle_release()
            if admission is None:
                raise PermissionError(
                    "no kernel-admitted source-cycle release is registered"
                )
            self._loading = True
            try:
                artifact = IndexedSourceCycle(
                    self.ledger, admission, charge_work, self._shared_cache
                )
            finally:
                self._loading = False
            try:
                if self._closed:
                    raise RuntimeError("source-cycle store closed during admission")
                if registered_source_cycle_release() != admission:
                    raise PermissionError(
                        "source-cycle approval changed during admission"
                    )
                artifact.require_active()
            except BaseException:
                artifact.close()
                raise
            lease = SourceCycleLease(self)
            self._artifact, self._lease = artifact, lease
            return lease

    def close(self) -> None:
        with self._lock:
            if self._artifact is not None:
                self._artifact.close()
            self._artifact, self._lease = None, None
            self._closed = True
