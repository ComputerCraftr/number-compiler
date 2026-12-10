"""Admission and decoding of the checked source-cycle release."""

from __future__ import annotations

import json
from collections.abc import Callable, Generator, Iterable
from contextlib import AbstractContextManager, contextmanager
from hashlib import sha256
from importlib.resources import files
from importlib.resources.abc import Traversable
from os import SEEK_END, SEEK_SET, environ
from typing import IO, TYPE_CHECKING, Final

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    require_integer,
)
from number_compiler.resources.ledger import (
    LedgerReservation,
    OwnedMemo,
    ResourceLedger,
)
from number_compiler.resources.lifecycle import cleanup_all
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.resources.process_cache import (
    MISSING,
    ProcessCache,
    get_process_cache,
)
from number_compiler.sequences.comma import source_cycle_store as authority
from number_compiler.sequences.comma.artifact_json import (
    decode_future_candidate_json,
)
from number_compiler.sequences.comma.kernel_admission import (
    KernelInstanceAdmission,
)
from number_compiler.sequences.comma.rational_entry_readout import (
    RationalEntryCut,
    admit_rational_entry,
)
from number_compiler.sequences.comma.source_cycle_candidate import (
    SourceCycleCandidate,
    SourceCycleRow,
    parse_source_cycle_candidate,
    parse_source_cycle_fork_prefix,
)
from number_compiler.sequences.comma.source_cycle_file_revision import (
    FileRevision,
    file_revision,
)
from number_compiler.sequences.comma.source_cycle_index import (
    INDEX_ASSET,
    INDEX_DIRECTORY_OFFSET,
    INDEX_SHA256,
    MAX_INDEX_BYTES,
    BlockSlice,
    SourceCycleIndex,
    decode_source_cycle_index,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    Position,
    Recipe,
    SectorKey,
    SourceStopObservation,
    Visit,
    parse_compact_round,
    source20_cycle_cut_from_blocks,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    DecimalSourceCut,
    EntrySector,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.compressed_index_source import (
        GrammarIndexQuery,
    )
    from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock
    from number_compiler.sequences.comma.grammar_entry_issuer import GrammarEntryCut
    from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease
    from number_compiler.sequences.comma.source_sector_candidate import SignedSourceCut
    from number_compiler.sequences.comma.weighted_index_locator import WeightedClock


_BLOCK_CACHE_VERSION: Final[str] = "comma-indexed-round-bytes-v1"
_BLOCK_ISSUER = object()
_FORK_PREFIX_PARSE_NODES: Final[int] = 32
_FORK_PREFIX_SCRATCH_NODES: Final[int] = 64


def _recipe_nodes(_key: SectorKey, item: Recipe) -> int:
    recipe, programs = item
    return (
        1
        + len(recipe)
        + sum(
            1
            + len(program.germ_displacement)
            + (
                len(program.entry_displacement)
                if isinstance(program, EntrySector)
                else 0
            )
            for program in programs.values()
        )
    )


class IndexedSourceCycle:
    """A single ledger's decoded action blocks and native export navigation."""

    def __init__(
        self,
        ledger: ResourceLedger,
        admission: KernelInstanceAdmission,
        charge_work: authority.WorkCharger,
        shared_cache: bool,
    ) -> None:
        self.ledger = ledger
        self.artifact_sha256 = admission.artifact_sha256
        self._cache = get_process_cache() if shared_cache else None
        self._generation = None if self._cache is None else self._cache.generation
        root = files("number_compiler")
        self._asset = root.joinpath(authority.SOURCE_CYCLE_ASSET)
        self._prepared_root = root
        self._retained = LedgerReservation(
            ledger, ledger.register("comma-source-cycle-index", "comma_query_artifact")
        )
        for counter in keys.INDEX_WORK_COUNTERS:
            ledger.bump(counter, 0)
        try:
            self._index = self._admit_index(root.joinpath(INDEX_ASSET), charge_work)
            with self._open_export() as reader:
                self._require_export_size(reader)
            self.require_active()
            self._rounds: OwnedMemo[SectorKey, Recipe] = OwnedMemo(
                ledger,
                ledger.register("comma-source-cycle-rounds", "query_memo"),
                node_cost=_recipe_nodes,
            )
        except BaseException:
            self._retained.close()
            raise
        self._scratch = ledger.register("comma-source-cycle-decode", "observer-scratch")
        self._cycle: SourceCycleCandidate | None = None
        self._cycle_fork_prefix: tuple[SourceCycleRow, SourceCycleRow] | None = None
        self._cycle_fork_revision: FileRevision | None = None
        self._prefix: authority.PrefixProgram | None = None
        self._closed = False
        self._weighted_clock: WeightedClock | CRTWeightedClock | None = None
        self._weighted_seal: tuple[object, ...] | None = None
        self._weighted_reservation: LedgerReservation | None = None
        self._weighted_revision: FileRevision | None = None
        self._initial_round_revision: FileRevision | None = None

    def _admit_index(
        self, path: Traversable, charge: authority.WorkCharger
    ) -> SourceCycleIndex:
        try:
            resource = path.open("rb")
        except OSError as exc:
            raise PermissionError("registered source-cycle index is missing") from exc
        with resource as reader:
            size = reader.seek(0, SEEK_END)
            if not INDEX_DIRECTORY_OFFSET <= size <= MAX_INDEX_BYTES:
                raise PermissionError("invalid registered source-cycle index size")
            charge(1 + (size + 65535) // 65536)
            self._retained.reserve(entries=1, nodes=16 + (size + 7) // 8)
            reader.seek(0, SEEK_SET)
            payload = reader.read(size + 1)
        self.ledger.bump(keys.COMMA_INDEX_READ_BYTES, len(payload))
        if len(payload) != size:
            raise PermissionError(
                "registered source-cycle index changed during admission"
            )
        return decode_source_cycle_index(payload, self.artifact_sha256)

    def require_active(self) -> None:
        if self._cache is not None and self._cache.generation != self._generation:
            raise PermissionError("stale source-cycle lease after cache reset")

    @property
    def clock_cache(self) -> ProcessCache | None:
        """Return this source owner's existing process cache."""
        self.require_active()
        return self._cache

    def export_revision(self) -> FileRevision | None:
        """Read the revision of the source's size-checked export."""
        with self._open_export() as reader:
            self._require_export_size(reader)
            return file_revision(reader)

    def clock_prefix(
        self,
        index: int,
        charge_work: authority.WorkCharger,
        charge_bits: authority.WorkCharger,
    ) -> int:
        return self._cut_prefix(index, None, charge_work, charge_bits)

    def clock_round(self, key: SectorKey, charge_work: authority.WorkCharger) -> Recipe:
        return self._round(key, charge_work)

    def initial_source_round(
        self, key: SectorKey, charge_work: authority.WorkCharger
    ) -> Recipe:
        """Read the initial action under one stable, source-owned revision."""
        self.require_active()
        revision = self.export_revision()
        if revision is None:
            raise PermissionError("initial action requires a stable source revision")
        if self._initial_round_revision is not None:
            if revision != self._initial_round_revision:
                raise PermissionError("initial action source revision changed")
        elif self._rounds.get(key) is not None:
            # A prior consumer may have populated the action before this receipt.
            self._block(self._index.locate_round(key), charge_work)
        recipe = self._round(key, charge_work)
        self.require_active()
        if self.export_revision() != revision:
            raise PermissionError("initial action source changed during issuance")
        if self._initial_round_revision is None:
            self._retained.reserve(entries=1, nodes=5)
            self._initial_round_revision = revision
        return recipe

    def prepared_entry_coordinates(self, charge: authority.WorkCharger) -> bytes:
        """Open the immutable Entry projection bound into this source index."""
        self.require_active()
        charge(1 + (len(self._index.relative) + 127) // 128)
        return self._index.relative

    def clock_cycle(self, charge_work: authority.WorkCharger) -> SourceCycleCandidate:
        return self._load_cycle(charge_work)

    def clock_workspace(self, *, nodes: int) -> AbstractContextManager[None]:
        """Reserve temporary traversal space in this source's own ledger."""
        return self.ledger.reservation(self._scratch, nodes=nodes)

    def clock_scratch(self) -> LedgerReservation:
        """Reserve incrementally against this live source's scratch owner."""
        self.require_active()
        if self._closed:
            raise PermissionError("closed source cannot issue clock scratch")
        return LedgerReservation(self.ledger, self._scratch)

    def clock_rounds(
        self,
        row: SourceCycleRow,
        position: Position,
        charge_work: authority.WorkCharger,
    ) -> Iterable[Recipe]:
        return self._rounds_for(row, position, charge_work)

    def _open_export(self) -> IO[bytes]:
        try:
            return self._asset.open("rb")
        except OSError as exc:
            raise PermissionError(
                "the registered source-cycle artifact is missing"
            ) from exc

    def _require_export_size(self, reader: IO[bytes]) -> None:
        if reader.seek(0, SEEK_END) != self._index.export_size:
            raise PermissionError("registered source-cycle export size changed")

    def _read_verified(self, reader: IO[bytes], block: BlockSlice) -> bytes:
        reader.seek(block.offset, SEEK_SET)
        payload = reader.read(block.size)
        self.ledger.bump(keys.COMMA_INDEX_BLOCK_READ_BYTES, len(payload))
        if len(payload) != block.size or sha256(payload).digest() != block.digest:
            raise PermissionError(
                "demanded source-cycle block differs from its proof-bound digest"
            )
        return payload

    def _read_shared(
        self, reader: IO[bytes], block: BlockSlice, stamp: FileRevision
    ) -> bytes:
        cache = self._cache
        if cache is None or not cache.enabled:
            return self._read_verified(reader, block)
        try:
            lease = cache.acquire(
                "comma-source-cycle-block",
                _BLOCK_CACHE_VERSION,
                (self.artifact_sha256, INDEX_SHA256, *stamp),
            )
        except BlockContextBudgetExceeded:
            return self._read_verified(reader, block)
        with lease:
            key = (block.digest,)
            stored = lease.get_issued(key, _BLOCK_ISSUER)
            if stored is not MISSING:
                if (
                    type(stored) is not bytes
                    or len(stored) != block.size
                    or sha256(stored).digest() != block.digest
                ):
                    raise PermissionError(
                        "shared source-cycle block lost its authenticated binding"
                    )
                self.ledger.bump(keys.COMMA_INDEX_SHARED_BLOCK_HITS)
                return stored
            payload = self._read_verified(reader, block)
            if file_revision(reader) != stamp:
                raise PermissionError(
                    "source-cycle export changed during block admission"
                )
            try:
                lease.put_issued(key, payload, _BLOCK_ISSUER)
            except BlockContextBudgetExceeded:
                pass
            return payload

    def _block(
        self,
        block: BlockSlice,
        charge: authority.WorkCharger,
        *,
        parser_nodes: int | None = None,
    ) -> bytes:
        # The authenticated geometry bounds both wire size and parser nodes.
        nodes = block.json_nodes if parser_nodes is None else parser_nodes
        if type(nodes) is not int or not 1 <= nodes <= block.json_nodes:
            raise ValueError("source-cycle parser node charge is invalid")
        charge(nodes + 1 + (block.size + 65535) // 65536)
        self.require_active()
        with self._open_export() as reader:
            self._require_export_size(reader)
            stamp = file_revision(reader)
            payload = (
                self._read_verified(reader, block)
                if stamp is None
                else self._read_shared(reader, block, stamp)
            )
            if stamp is not None and file_revision(reader) != stamp:
                raise PermissionError(
                    "source-cycle export changed during block admission"
                )
        self.require_active()
        return payload

    def _load_cycle(self, charge: authority.WorkCharger) -> SourceCycleCandidate:
        if self._cycle is None:
            block = self._index.cycle
            with self.ledger.reservation(
                self._scratch, nodes=block.json_nodes + 2 * ((block.size + 8) // 8)
            ):
                value = parse_source_cycle_candidate(self._block(block, charge) + b"\n")
                self._retained.reserve(entries=1, nodes=1 + len(value.rows))
                self._cycle = value
                self.ledger.bump(keys.COMMA_INDEX_CYCLE_DECODES)
        return self._cycle

    def clock_cycle_fork_prefix(
        self, charge_work: authority.WorkCharger
    ) -> tuple[SourceCycleRow, SourceCycleRow]:
        """Issue the first source action and its selected successor only."""
        self.require_active()
        if self._closed:
            raise PermissionError("closed source cannot issue a cycle prefix")
        revision = self.export_revision()
        if revision is None:
            raise PermissionError("cycle prefix requires a stable source revision")
        if self._cycle_fork_prefix is not None:
            if revision != self._cycle_fork_revision:
                raise PermissionError("source-cycle prefix revision changed")
            self.require_active()
            return self._cycle_fork_prefix
        block = self._index.cycle
        with self.ledger.reservation(
            self._scratch,
            nodes=_FORK_PREFIX_SCRATCH_NODES + 2 * ((block.size + 7) // 8),
        ):
            payload = self._block(
                block, charge_work, parser_nodes=_FORK_PREFIX_PARSE_NODES
            )
            rows = parse_source_cycle_fork_prefix(payload)
            if self.export_revision() != revision:
                raise PermissionError("source-cycle export changed during prefix issue")
            self.require_active()
            self._retained.reserve(entries=1, nodes=3)
            self._cycle_fork_prefix = rows
            self._cycle_fork_revision = revision
            return rows

    def branch(
        self,
        index: int,
        *,
        charge_work: authority.WorkCharger,
        charge_bits: authority.WorkCharger,
    ) -> int:
        """Read the selected physical child at a one-based fork coordinate."""
        index = require_integer(index, "comma fork index", 1)
        cycle = self._load_cycle(charge_work)
        charge_work(1)
        charge_bits(index.bit_length())
        position = (index - 1) % len(cycle.rows)
        # The checked source-20 first fork selects the northern child at the
        # authenticated cycle origin. Ordered adjacency ties each later
        # selection to the next row, including the closing edge.
        choice = (
            cycle.rows[0].kind if position == 0 else cycle.rows[position - 1].selected
        )
        return 0 if choice == "N" else 1

    def clock_prefix_program(
        self, charge_work: authority.WorkCharger
    ) -> authority.PrefixProgram:
        """Return the checked short source program under this live owner."""
        self.require_active()
        if self._closed:
            raise PermissionError("closed source cannot issue its prefix program")
        if self._prefix is None:
            block = self._index.prefix
            with self.ledger.reservation(
                self._scratch, nodes=block.json_nodes + (block.size + 7) // 8
            ):
                value = authority.parse_source20_prefix(
                    decode_future_candidate_json(self._block(block, charge_work))
                )
                nodes = len(value.startup) + sum(
                    1 + len(row.displacements) for row in value.sectors
                )
                self._retained.reserve(entries=1, nodes=nodes)
                self._prefix = value
                self.ledger.bump(keys.COMMA_INDEX_PREFIX_DECODES)
        self.require_active()
        return self._prefix

    def _cut_prefix(
        self,
        index: int,
        visit: Visit | None,
        charge: authority.WorkCharger,
        bits: authority.WorkCharger,
    ) -> int:
        return self.clock_prefix_program(charge).cut(index, charge, bits, visit)

    def _round(self, key: SectorKey, charge: authority.WorkCharger) -> Recipe:
        charge(1)
        found = self._rounds.get(key)
        if found is not None:
            self.ledger.bump(keys.COMMA_INDEX_ROUND_HITS)
            return found
        block = self._index.locate_round(key)
        with self.ledger.reservation(
            self._scratch, nodes=block.json_nodes + (block.size + 7) // 8
        ):
            raw: object = json.loads(self._block(block, charge))
            decoded, recipe = parse_compact_round(raw)
            if decoded != key:
                raise PermissionError(
                    "indexed action block has a different semantic source"
                )
            self._rounds[key] = recipe
            self.ledger.bump(keys.COMMA_INDEX_ROUND_DECODES)
            return recipe

    @contextmanager
    def clock_recipe(
        self, key: SectorKey, charge: authority.WorkCharger
    ) -> Generator[Recipe, None, None]:
        """Open one authenticated recipe for a fold, without retaining the row."""
        charge(1)
        found = self._rounds.get(key)
        if found is not None:
            self.ledger.bump(keys.COMMA_INDEX_ROUND_HITS)
            yield found
            return
        block = self._index.locate_round(key)
        with self.ledger.reservation(
            self._scratch, nodes=block.json_nodes + (block.size + 7) // 8
        ):
            raw: object = json.loads(self._block(block, charge))
            decoded, recipe = parse_compact_round(raw)
            if decoded != key:
                raise PermissionError("weighted clock has a different semantic source")
            self.ledger.bump(keys.COMMA_INDEX_ROUND_DECODES)
            yield recipe

    @staticmethod
    def _clock_seal(clock: WeightedClock | CRTWeightedClock) -> tuple[object, ...]:
        from number_compiler.sequences.comma.weighted_index_locator import WeightedClock

        if type(clock) is WeightedClock:
            return (
                id(clock),
                id(clock.root),
                clock.root.action,
                clock.denominator,
                clock.geometric,
                clock.lower_digits,
                clock.upper_digits,
                clock.rounds,
            )
        from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock

        if type(clock) is not CRTWeightedClock:
            raise PermissionError("weighted clock has a foreign receipt type")
        return (
            id(clock),
            id(clock.owner),
            clock.revision,
            id(clock.data),
            id(clock.data.nodes),
            id(clock.data.arcs),
            id(clock.data.starts),
            id(clock.data.graph),
            id(clock.data.terms),
            id(clock.data.arc_cover),
            clock.data.denominator,
            clock.data.wrap,
            clock.scale,
            clock.constant,
            clock.denominator,
            clock.geometric,
            clock.lower_digits,
            clock.upper_digits,
            clock.cycle_group.cycles_scale,
            clock.cycle_group.cycles_constant,
            clock.cycle_group.prefix,
            clock.cycle_group.seams,
            clock.cycle_group.advance,
            clock.origin_group,
        )

    def require_weighted_clock(self) -> WeightedClock | CRTWeightedClock:
        """Validate a previously issued clock without constructing one."""
        self.require_active()
        clock = self._weighted_clock
        if self._closed or clock is None or self._weighted_reservation is None:
            raise PermissionError("weighted source clock has not been issued")
        if self._weighted_reservation.retired:
            raise PermissionError("weighted source clock reservation has been retired")
        self.ledger.tighten_limits(None, None)
        try:
            self.ledger.validate_reservation(self._weighted_reservation)
        except (ValueError, RuntimeError) as error:
            raise PermissionError(
                "weighted source clock reservation is stale"
            ) from error
        with self._open_export() as reader:
            self._require_export_size(reader)
            stamp = file_revision(reader)
        from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock

        if (
            stamp is None
            or stamp != self._weighted_revision
            or (type(clock) is CRTWeightedClock and clock.revision != stamp)
        ):
            raise PermissionError("weighted clock source revision changed")
        if self._weighted_seal != self._clock_seal(clock):
            raise PermissionError("weighted clock lost its source geometry")
        self.require_active()
        return clock

    def existing_weighted_clock(self) -> WeightedClock | CRTWeightedClock | None:
        """Return the current validated receipt without issuing one."""
        self.require_active()
        if self._weighted_clock is None:
            return None
        return self.require_weighted_clock()

    def allows_contracted_clock(self, index: int | None = None) -> bool:
        """Admit a cost-qualified literal request or an issued source clock."""
        setting = environ.get("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX")
        if setting is not None:
            return setting == "1"
        if index is not None:
            from number_compiler.sequences.comma.source_initial_action import (
                FIRST_POST_FORK_INDEX,
            )

            if index >= FIRST_POST_FORK_INDEX:
                return True
        clock = self._weighted_clock
        if clock is None:
            return False
        from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock

        return type(clock) is CRTWeightedClock

    def retire_provisional_clock(self, clock: WeightedClock | CRTWeightedClock) -> None:
        """Release a newly issued receipt before an exact fallback."""
        self.require_active()
        reservation = self._weighted_reservation
        if self._weighted_clock is not clock or reservation is None:
            raise PermissionError("provisional weighted clock changed")
        if reservation.retired or self._weighted_seal != self._clock_seal(clock):
            raise PermissionError("provisional weighted clock lost its authority")
        self.ledger.validate_reservation(reservation)
        reservation.close()
        self._weighted_clock = None
        self._weighted_seal = None
        self._weighted_reservation = None
        self._weighted_revision = None

    def weighted_clock(
        self,
        work: authority.WorkCharger,
        bits: authority.WorkCharger,
        *,
        contracted_only: bool = False,
    ) -> WeightedClock | CRTWeightedClock:
        from number_compiler.sequences.comma.weighted_index_locator import (
            build_weighted_clock,
        )

        if self._weighted_clock is not None:
            clock = self.require_weighted_clock()
            work(1)
            return clock
        self.require_active()
        if self._closed:
            raise PermissionError("closed source cannot issue a weighted clock")
        with self._open_export() as reader:
            self._require_export_size(reader)
            stamp = file_revision(reader)
        if stamp is None:
            raise PermissionError("weighted clock requires a stable source revision")

        def reserve_clock() -> LedgerReservation:
            return LedgerReservation(
                self.ledger,
                self.ledger.register("comma-weighted-clock", "comma_query_artifact"),
            )

        reservation = reserve_clock()
        try:
            if (
                contracted_only
                or environ.get("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX") == "1"
            ):
                from number_compiler.sequences.comma.crt_prepared_index import (
                    PREPARED_ASSET,
                    load_prepared_clock,
                )

                try:
                    clock = load_prepared_clock(
                        self._prepared_root.joinpath(PREPARED_ASSET),
                        self._index.prepared_digest,
                        self,
                        stamp,
                        work,
                        lambda nodes: reservation.reserve(nodes=nodes),
                    )
                except BlockContextBudgetExceeded:
                    if contracted_only:
                        raise
                    reservation.close()
                    reservation = reserve_clock()
                    clock = build_weighted_clock(
                        self, work, bits, lambda nodes: reservation.reserve(nodes=nodes)
                    )
            else:
                clock = build_weighted_clock(
                    self, work, bits, lambda nodes: reservation.reserve(nodes=nodes)
                )
            with self._open_export() as reader:
                self._require_export_size(reader)
                if file_revision(reader) != stamp:
                    raise PermissionError(
                        "weighted clock source changed during construction"
                    )
            self.require_active()
            if self._closed:
                raise PermissionError(
                    "source closed during weighted clock construction"
                )
            seal = self._clock_seal(clock)
            reservation.reserve(entries=1)
        except BaseException:
            reservation.close()
            raise
        self._weighted_clock = clock
        self._weighted_seal = seal
        self._weighted_reservation = reservation
        self._weighted_revision = stamp
        return clock

    def _rounds_for(
        self, row: SourceCycleRow, source: Position, charge: authority.WorkCharger
    ) -> Iterable[Recipe]:
        phase = row.phase
        for number in range(row.crossings + 1):
            recipe = self._round((phase, source), charge)
            yield recipe
            if number < row.crossings:
                terminal = recipe[0][-1]
                successor = terminal.successor
                if (
                    terminal.action != "Cross"
                    or successor is None
                    or successor[:3] != ("Entry", 1, 1)
                ):
                    raise ValueError("source-cycle release has a different crossing")
                source = ("Entry", 1, 0, successor[3])
                phase = (phase + 1) % authority.SOURCE_PERIOD

    def select_cut(
        self,
        index: int,
        *,
        charge_work: authority.WorkCharger,
        charge_bits: authority.WorkCharger,
        spatial: bool,
        visit: Visit | None = None,
        observe_stop: Callable[[SourceStopObservation], None] | None = None,
    ) -> DecimalSourceCut:
        require_integer(index, "source20 literal index", 0)
        if (
            environ.get("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX") is None
            and visit is None
            and observe_stop is None
        ):
            from number_compiler.sequences.comma.source_initial_action import (
                FIRST_POST_FORK_INDEX,
                initial_source_cut,
            )

            initial = initial_source_cut(
                self, index + 1, charge_work, charge_bits, spatial=spatial
            )
            if initial is not None:
                return initial
            if index + 1 == FIRST_POST_FORK_INDEX:
                from number_compiler.sequences.comma.source_initial_clock import (
                    first_post_fork_value,
                )

                child = first_post_fork_value(self, index + 1, charge_work, charge_bits)
                if child is not None:
                    from number_compiler.sequences.comma.source_sector_candidate import (
                        SignedSourceCut,
                    )

                    return SignedSourceCut(0, 0, child)
            if FIRST_POST_FORK_INDEX < index + 1:
                from number_compiler.sequences.comma.source_initial_clock import (
                    receiving_round_value,
                )

                value = receiving_round_value(self, index + 1, charge_work, charge_bits)
                if value is not None:
                    from number_compiler.sequences.comma.source_sector_candidate import (
                        SignedSourceCut,
                    )

                    return SignedSourceCut(0, 0, value)
        if (
            visit is None
            and observe_stop is None
            and self.allows_contracted_clock(index + 1)
        ):
            from number_compiler.sequences.comma.weighted_index_locator import (
                ORIGIN_INDEX,
                LiteralIndexQuery,
                literal_cut,
                locate_source,
            )

            if index + 1 >= ORIGIN_INDEX:
                from number_compiler.sequences.comma.crt_weighted_clock import (
                    CRTWeightedClock,
                )

                prior_clock = self._weighted_clock
                try:
                    clock = self.weighted_clock(
                        charge_work, charge_bits, contracted_only=True
                    )
                except BlockContextBudgetExceeded:
                    clock = None
                if type(clock) is CRTWeightedClock:
                    try:
                        with self.ledger.reservation(
                            self._scratch,
                            nodes=64
                            + 8
                            * (
                                (
                                    index.bit_length()
                                    + clock.denominator.bit_length()
                                    + 63
                                )
                                // 64
                            ),
                        ):
                            query = LiteralIndexQuery(
                                index + 1, charge_work, charge_bits
                            )
                            located = locate_source(
                                clock, self, query, charge_work, charge_bits
                            )
                            result = literal_cut(
                                located, index + 1, charge_work, charge_bits
                            )
                        self.require_active()
                    except BaseException:
                        if prior_clock is None:
                            self.retire_provisional_clock(clock)
                        raise
                    if not isinstance(result, RationalEntryCut) or (
                        result.admits_all_band_operands()
                    ):
                        return result
                    if prior_clock is None:
                        # No earlier cut can reference this provisional clock.
                        self.retire_provisional_clock(clock)
        return source20_cycle_cut_from_blocks(
            index,
            charge_work=charge_work,
            charge_bits=charge_bits,
            prefix_cut=lambda cut, visitor: self._cut_prefix(
                cut, visitor, charge_work, charge_bits
            ),
            prelude=lambda number, source: self._round(
                (5 + number, source), charge_work
            ),
            cycle=lambda: self._load_cycle(charge_work),
            rounds_for=lambda row, source: self._rounds_for(row, source, charge_work),
            visit=visit,
            observe_stop=observe_stop,
            spatial=spatial,
        )

    def select_grammar_cut(
        self,
        lease: SourceCycleLease,
        query: GrammarIndexQuery,
        *,
        charge_work: authority.WorkCharger,
        charge_bits: authority.WorkCharger,
    ) -> GrammarEntryCut | SignedSourceCut:
        from number_compiler.sequences.comma.grammar_entry_issuer import (
            locate_grammar_cut,
        )

        return locate_grammar_cut(
            lease, query, self, charge_work=charge_work, charge_bits=charge_bits
        )

    def select_rational_cut(
        self,
        index: int,
        *,
        charge_work: authority.WorkCharger,
        charge_bits: authority.WorkCharger,
    ) -> RationalEntryCut | None:
        from number_compiler.sequences.comma.source_clock_cache import (
            issued_source_clock,
        )

        clock = issued_source_clock(
            self,
            repeat_action=False,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        if len(clock) != 3:
            raise ValueError("source-clock returned an unexpected cycle action")
        weight, exponent, sector = clock
        return admit_rational_entry(
            index,
            exponent,
            sector,
            weight.numerator_scale,
            weight.numerator_offset,
            weight.denominator,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )

    def close(self) -> None:
        if self._closed:
            return
        self._prefix = None
        self._cycle = None
        self._weighted_clock = None
        self._weighted_seal = None
        self._initial_round_revision = None
        if self._weighted_reservation is not None:
            self._weighted_reservation.close()
            self._weighted_reservation = None
        cleanup_all((self._rounds.dispose, self._retained.close))
        self._closed = True


# The same source owner is shared with its checked clock and Entry consumers.
