"""Protected dyadic tiles for a source-issued GF(2) predecessor word."""

from __future__ import annotations

from contextlib import ExitStack
from itertools import chain
from typing import TYPE_CHECKING, Self

from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.arithmetic.fields.morphism_core import AffineCocycle, binary_power
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.hashlife.tiles.tiles import TileAlphabet, TileArena, TileLease
from number_compiler.kernels import periodic_quotient_tile_kernel
from number_compiler.resources.ledger import OwnedMemo, ResourceLedger
from number_compiler.resources.metric_keys import fermat as keys
from number_compiler.resources.payload_contracts import (
    PayloadAuditContribution,
    PayloadAuditEntry,
    PayloadAuditStoreBinding,
)
from number_compiler.sequences.power_numbers.predecessor_source import PredecessorSource

if TYPE_CHECKING:
    from number_compiler.sequences.power_numbers.fermat_binary_pair_fold import (
        FermatBinaryFoldAction,
    )

_TileKey = tuple[tuple[int, ...], int, int]
_TileValue = tuple[TileLease, int]
_BandKey = tuple[int, tuple[tuple[tuple[int, ...], int, int], ...]]


def _audit_predecessor_tiles(ledger: object, root: object) -> PayloadAuditContribution:
    if type(root) is not PredecessorTileReader or ledger is not root.ledger:
        raise ValueError("predecessor tile audit has a foreign owner")
    return root.audit_payloads()


class PredecessorTileReader:
    """Read bounded binary windows from the exact issued predecessor source.

    Each retained dyadic tile is keyed by its complete short motif, initial
    phase and width. A lookup precedes opening its children. The source and
    its physical bounds are checked at every request; no candidate root or
    signed numerator combination is inferred from this word.
    """

    def __init__(self, source: PredecessorSource, ledger: ResourceLedger) -> None:
        if type(source) is not PredecessorSource or type(ledger) is not ResourceLedger:
            raise TypeError("predecessor tiles require an issued source and ledger")
        source.validate()
        self.source = source
        self._issued_source = source
        self.ledger = ledger
        self._binding = source.source_snapshot()
        period = source.period
        shift = source.shift * pow(2, source.k, source.period_length)
        self._motifs = (
            period,
            tuple(
                bit ^ period[(index - shift) % len(period)]
                for index, bit in enumerate(period)
            ),
        )
        self._motif_binding = self._motifs
        self._closed = False
        self._arena = TileArena(ledger)
        self._alphabet = self._arena.intern_alphabet(
            TileAlphabet(3, 2, 2, 2, "gf2-predecessor", "v1")
        )
        owner = ledger.register(
            f"predecessor-bit-tiles-{ledger.owner_count}", "query_memo"
        )
        self._tiles: OwnedMemo[_TileKey, _TileValue] = OwnedMemo(ledger, owner)
        band_owner = ledger.register(
            f"predecessor-seam-bands-{ledger.owner_count}", "query_memo"
        )
        self._bands: OwnedMemo[_BandKey, int] = OwnedMemo(ledger, band_owner)
        self._audit_tiles = self._tiles.audit_container
        self._audit_bands = self._bands.audit_container
        ledger.register_execution_root(self)
        ledger.register_payload_audit_contract(
            self,
            "power_numbers",
            (
                PayloadAuditStoreBinding(
                    owner,
                    "_audit_tiles",
                    "query_memo",
                    ("source", "_issued_source", "_arena", "_motifs", "_motif_binding"),
                ),
                PayloadAuditStoreBinding(band_owner, "_audit_bands", "query_memo"),
            ),
            _audit_predecessor_tiles,
        )

    def audit_payloads(self) -> PayloadAuditContribution:
        self._require_source()
        if (
            self._tiles.audit_container is not self._audit_tiles
            or self._bands.audit_container is not self._audit_bands
        ):
            raise ValueError("predecessor tile stores have changed")
        period, second_motif = self._motifs
        expected_second = tuple(
            bit
            ^ period[
                (index - self.source.shift * pow(2, self.source.k, len(period)))
                % len(period)
            ]
            for index, bit in enumerate(period)
        )
        if period != self.source.period or second_motif != expected_second:
            raise ValueError("predecessor motifs have changed")
        approved: list[PayloadAuditEntry] = []
        invalid: list[PayloadAuditEntry] = []
        for key, value in self._tiles.items():
            try:
                motif, phase, level = key
                lease, word = value
                if (
                    type(motif) is not tuple
                    or len(motif) != self.source.period_length
                    or motif not in (period, second_motif)
                    or type(phase) is not int
                    or not 0 <= phase < len(motif)
                    or type(level) is not int
                    or not 0 <= level <= 6
                    or type(lease) is not TileLease
                    or type(word) is not int
                ):
                    raise ValueError("invalid predecessor tile metadata")
                record = self._arena.resolve(lease.tile)
                width = 1 << level
                expected = sum(
                    motif[(phase + bit) % len(motif)] << bit for bit in range(width)
                )
                valid = (
                    record.level == level
                    and word == expected
                    and all(
                        self._arena.point(lease.tile, bit) == (word >> bit) & 1
                        for bit in range(width)
                    )
                )
            except (TypeError, ValueError, KeyError, AttributeError, IndexError):
                valid = False
            target = approved if valid else invalid
            target.extend(
                (
                    PayloadAuditEntry(self._tiles.owner, key),
                    PayloadAuditEntry(self._tiles.owner, value),
                )
            )
        for band_key, band_value in self._bands.items():
            try:
                phase, segments = band_key
                if (
                    type(phase) is not int
                    or phase != self.source.phase
                    or type(segments) is not tuple
                    or len(segments) != 2
                    or any(
                        type(segment) is not tuple
                        or len(segment) != 3
                        or type(segment[0]) is not tuple
                        or len(segment[0]) != self.source.period_length
                        or any(
                            type(bit) is not int or bit not in (0, 1)
                            for bit in segment[0]
                        )
                        or type(segment[1]) is not int
                        or not 0 <= segment[1] < self.source.period_length
                        or type(segment[2]) is not int
                        or not 1 <= segment[2] <= 64
                        for segment in segments
                    )
                ):
                    raise ValueError("invalid predecessor seam metadata")
                width = sum(segment[2] for segment in segments)
                if width > 64:
                    raise ValueError("predecessor seam is wider than one word")
                if (
                    segments[0][0] != period
                    or segments[1][0] != second_motif
                    or segments[1][1] != (segments[0][1] + segments[0][2]) % len(period)
                ):
                    raise ValueError("predecessor seam changed its source order")
                position = 0
                expected = 0
                for motif, start, count in segments:
                    for bit in range(count):
                        expected |= motif[(start + bit) % len(motif)] << (
                            position + bit
                        )
                    position += count
                valid = type(band_value) is int and band_value == expected
            except (TypeError, ValueError, KeyError, AttributeError, IndexError):
                valid = False
            target = approved if valid else invalid
            target.extend(
                (
                    PayloadAuditEntry(self._bands.owner, band_key),
                    PayloadAuditEntry(self._bands.owner, band_value),
                )
            )
        return PayloadAuditContribution(tuple(approved), tuple(invalid))

    def _require_source(self) -> None:
        if self._closed:
            raise ValueError("predecessor tile reader is closed")
        if (
            type(self.source) is not PredecessorSource
            or self.source is not self._issued_source
        ):
            raise ValueError("predecessor tile reader has a foreign source")
        self.source.validate()
        if self.source.source_snapshot() != self._binding:
            raise ValueError("predecessor tile reader source has changed")
        if (
            self._motifs is not self._motif_binding
            or self._motifs[0] is not self.source.period
        ):
            raise ValueError("predecessor tile reader motif has changed")

    def band_segments(
        self, start: int, count: int
    ) -> tuple[tuple[tuple[int, ...], int, int], ...]:
        """Issue the ordered periodic sections intersecting one physical band."""
        self._require_source()
        if type(start) is not int or type(count) is not int:
            raise TypeError("predecessor band coordinates must be exact integers")
        if start < 0 or not 0 <= count <= 64 or start + count > self.source.length:
            raise ValueError("predecessor band lies outside its bounded source")
        return self._segments(start, count)

    def _segments(
        self, start: int, count: int
    ) -> tuple[tuple[tuple[int, ...], int, int], ...]:
        if not count:
            return ()
        source = self.source
        modulus = source.period_length
        spacing = 1 << source.k
        first, second = source.shift * spacing, source.degree * spacing
        result: list[tuple[tuple[int, ...], int, int]] = []
        position, end = start, start + count
        while position < end:
            first_active = position >= first
            second_active = position >= second
            stop = min(
                end, first if not first_active else second if not second_active else end
            )
            motif = self._motifs[int(first_active)]
            if second_active:
                raise ArithmeticError("predecessor band passed its physical width")
            result.append((motif, position % modulus, stop - position))
            position = stop
        return tuple(result)

    def fermat_fold(self, width: int) -> FermatBinaryFoldAction:
        """Fold the source word with the checked negacyclic binary SLP action."""
        from number_compiler.sequences.power_numbers.fermat_binary_pair_fold import (
            MAX_SLP_INTEGER_BITS,
            fold_binary_slp,
        )
        from number_compiler.sequences.power_numbers.fermat_signed_reducer import (
            MAX_FERMAT_FOLD_WIDTH,
        )

        self._require_source()
        if type(width) is not int or not 1 <= width <= MAX_FERMAT_FOLD_WIDTH:
            raise ValueError("Fermat fold width exceeds its existing bound")
        if self.source.length.bit_length() > MAX_SLP_INTEGER_BITS:
            raise ValueError("predecessor SLP length exceeds its existing bound")
        scratch = RunArithmeticWorkspace.for_ledger(
            self.ledger, "fermat_predecessor_fold"
        )
        with scratch.scope():
            scratch.require_bits(32 * (width + self.source.length.bit_length() + 256))
            with self.ledger.reservation(scratch.owner, entries=128, nodes=128):
                arena, root = self._source_slp()
                action = fold_binary_slp(arena, root, width=width)
        self._require_source()
        return action

    def cyclic_fold(self, width: int) -> int:
        """Fold the same authenticated source modulo 2**width minus one."""
        from number_compiler.sequences.power_numbers.fermat_binary_pair_fold import (
            MAX_SLP_INTEGER_BITS,
        )
        from number_compiler.sequences.power_numbers.fermat_signed_reducer import (
            MAX_FERMAT_FOLD_WIDTH,
        )

        self._require_source()
        if type(width) is not int or not 1 <= width <= MAX_FERMAT_FOLD_WIDTH:
            raise ValueError("cyclic fold width exceeds its existing bound")
        if self.source.length.bit_length() > MAX_SLP_INTEGER_BITS:
            raise ValueError("predecessor SLP length exceeds its existing bound")
        scratch = RunArithmeticWorkspace.for_ledger(
            self.ledger, "mersenne_predecessor_fold"
        )
        with scratch.scope():
            scratch.require_bits(32 * (width + self.source.length.bit_length() + 256))
            with self.ledger.reservation(scratch.owner, entries=128, nodes=128):
                arena, root = self._source_slp()
                modulus = (1 << width) - 1

                def multiply(left: int, right: int) -> int:
                    return left * right % modulus

                def add(left: int, right: int) -> int:
                    return (left + right) % modulus

                identity = AffineCocycle(1 % modulus, 0)

                def join(
                    low: AffineCocycle[int], high: AffineCocycle[int]
                ) -> AffineCocycle[int]:
                    return high.then(low, multiply=multiply, add=add)

                values = fold_slp_dag(
                    arena,
                    root,
                    empty_value=identity,
                    terminal_value=lambda bit: AffineCocycle(
                        2 % modulus, bit % modulus
                    ),
                    concatenate=join,
                    repeat=lambda block, count: (
                        binary_power(
                            block, count, identity=identity, compose=join
                        ).value
                    ),
                )
                result = values[root].addend
        self._require_source()
        return result

    def _source_slp(self) -> tuple[SLPArena, int]:
        arena = SLPArena()
        parts: list[int] = []
        for motif, phase, length in self._segments(0, self.source.length):
            period = len(motif)
            if length < period:
                parts.append(
                    arena.concat_many(
                        arena.terminal(motif[(phase + index) % period])
                        for index in range(length)
                    )
                )
                continue
            cycle = arena.concat_many(
                arena.terminal(motif[(phase + index) % period])
                for index in range(period)
            )
            copies, remainder = divmod(length, period)
            parts.append(arena.repeat(cycle, copies))
            parts.append(
                arena.concat_many(
                    arena.terminal(motif[(phase + index) % period])
                    for index in range(remainder)
                )
            )
        return arena, arena.concat_many(parts)

    def _tile(self, motif: tuple[int, ...], phase: int, level: int) -> int:
        key = (motif, phase, level)
        cached = self._tiles.get(key)
        if cached is not None:
            self.ledger.bump(keys.FERMAT_PREDECESSOR_TILE_HITS)
            return cached[1]
        pending = [(phase, level, False)]
        while pending:
            current_phase, current_level, ready = pending.pop()
            current = (motif, current_phase, current_level)
            if current in self._tiles:
                continue
            if current_level == 0:
                digit = motif[current_phase]
                lease = self._arena.leaf(self._alphabet, digit)
                value = digit
            elif not ready:
                child_level = current_level - 1
                right_phase = (current_phase + (1 << child_level)) % len(motif)
                pending.append((current_phase, current_level, True))
                pending.append((right_phase, child_level, False))
                pending.append((current_phase, child_level, False))
                continue
            else:
                child_level = current_level - 1
                right_phase = (current_phase + (1 << child_level)) % len(motif)
                left, right = (
                    self._tiles[(motif, current_phase, child_level)],
                    self._tiles[(motif, right_phase, child_level)],
                )
                lease = self._arena.join(left[0].tile, right[0].tile)
                value = left[1] | (right[1] << (1 << child_level))
            try:
                self._tiles[current] = (lease, value)
            except BaseException:
                lease.close()
                raise
            self.ledger.bump(keys.FERMAT_PREDECESSOR_TILE_BUILDS)
        return self._tiles[key][1]

    def read_band(self, start: int, count: int) -> int:
        """Return up to 64 physical bits packed least-significant bit first."""
        segments = self.band_segments(start, count)
        band_key = (self.source.phase, segments)
        if len(segments) > 1:
            cached = self._bands.get(band_key)
            if cached is not None:
                self.ledger.bump(keys.FERMAT_PREDECESSOR_SEAM_HITS)
                return cached
        # A previously certified whole tile can cover a differently aligned
        # cut. Check that source motif and exact phase before opening children
        # or asking the native leaf to reconstruct the seam.
        packed = offset = hits = 0
        for motif, phase, length in segments if self._tiles else ():
            covered: tuple[int, int] | None = None
            for level in range((length - 1).bit_length(), 7):
                width = 1 << level
                alignment = (start + offset) % width
                # A retained tile need not have started at a physical dyadic
                # boundary. Its authenticated motif and phase suffice to find
                # any covered subword, including one issued at another cut.
                shifts = range(min(width - length + 1, len(motif)))
                for shift in chain((0, alignment), shifts):
                    if shift + length > width:
                        continue
                    tile = self._tiles.get((motif, (phase - shift) % len(motif), level))
                    if tile is not None:
                        covered = tile[1], shift
                        break
                if covered is not None:
                    break
            if covered is None:
                break
            word, shift = covered
            packed |= ((word >> shift) & ((1 << length) - 1)) << offset
            offset += length
            hits += 1
        if hits and hits == len(segments):
            self.ledger.bump(keys.FERMAT_PREDECESSOR_TILE_HITS, hits)
            if len(segments) > 1:
                self._bands[band_key] = packed
                self.ledger.bump(keys.FERMAT_PREDECESSOR_SEAM_HITS)
            self._require_source()
            return packed
        if len(segments) > 1:
            pieces: list[tuple[int, int]] = []
            for motif, phase, length in segments:
                while length:
                    level = length.bit_length() - 1
                    width = 1 << level
                    found = self._tiles.get((motif, phase, level))
                    if found is None:
                        pieces = []
                        break
                    pieces.append((found[1], width))
                    phase = (phase + width) % len(motif)
                    length -= width
                if not pieces:
                    break
            if pieces:
                result = offset = 0
                for word, width in pieces:
                    result |= word << offset
                    offset += width
                self._bands[band_key] = result
                self.ledger.bump(keys.FERMAT_PREDECESSOR_SEAM_HITS)
                self._require_source()
                return result
            kernel = periodic_quotient_tile_kernel()
            if kernel is not None:
                packed_segments = tuple(
                    (
                        sum(bit << index for index, bit in enumerate(motif)),
                        phase,
                        width,
                    )
                    for motif, phase, width in segments
                )
                packed = kernel(self.source.period_length, packed_segments)
                if type(packed) is not int or not 0 <= packed < (1 << count):
                    raise ValueError("native predecessor tile returned an invalid word")
                self._require_source()
                self._bands[band_key] = packed
                self.ledger.bump(keys.FERMAT_PREDECESSOR_NATIVE_CALLS)
                return packed
        packed = output_offset = 0
        for motif, phase, length in segments:
            while length:
                level = length.bit_length() - 1
                width = 1 << level
                packed |= self._tile(motif, phase, level) << output_offset
                phase = (phase + width) % len(motif)
                output_offset += width
                length -= width
        self._require_source()
        if len(segments) > 1:
            self._bands[band_key] = packed
        return packed

    def close(self) -> None:
        if self._closed:
            return
        self.ledger.remove_payload_audit_contract(self, "power_numbers")
        with ExitStack() as cleanup:
            cleanup.callback(self._tiles.dispose)
            cleanup.callback(self._bands.dispose)
            for lease, _value in self._tiles.values():
                cleanup.callback(lease.close)
        self._closed = True

    def __enter__(self) -> Self:
        self._require_source()
        return self

    def __exit__(self, *_exception: object) -> None:
        self.close()
