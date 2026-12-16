"""Shared XOR reversal source owner and bounded literal fallback."""

from __future__ import annotations

from os import environ
from threading import RLock
from typing import TYPE_CHECKING

from number_compiler.api.query_types import MAX_SPATIAL_BAND_DIGITS
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import (
    reverse_radix_integer,
    value_from_lsd_digits,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.resources.ledger import ResourceLedger

if TYPE_CHECKING:
    from number_compiler.api.query_types import Xor2Rev8TermQuery, Xor3Rev8TermQuery

    from .anchored_chart import AnchoredXor2Source
    from .cartier import CartierSource
    from .contact import ContactSource
    from .growing_cartier import GrowingCartierSource
    from .padded_pair import PaddedPairSource
    from .periodic_width import PeriodicWidthSource
    from .spatial_rows import SpatialOctalWord
    from .translation import TranslationSource


_CARTIER_COMPILED_SECTIONS = "xor_rev8_cartier_compiled_sections"
_LITERAL_STEPS = "xor_rev8_literal_steps"
_LITERAL_DIGIT_READS = "xor_rev8_literal_digit_reads"
_LITERAL_ENDPOINTS = "xor_rev8_literal_endpoints"
_ZERO_BAND_DIGITS = "xor_rev8_zero_band_digits"
_CARTIER_ENDPOINTS = "xor_rev8_cartier_endpoints"
_PADDED_PAIR_ENDPOINTS = "xor_rev8_padded_pair_endpoints"
_PADDED_ENTRY_ADMISSIONS = "xor_rev8_padded_entry_admissions"
_FIXED_CHART_ADMISSIONS = "xor_rev8_fixed_chart_admissions"
_GROWING_CARTIER_ADMISSIONS = "xor_rev8_growing_cartier_admissions"
_CHART_ENTRY_ADMISSIONS = "xor_rev8_chart_entry_admissions"
_SHRINKING_CHART_MATERIALIZATIONS = "xor_rev8_shrinking_chart_materializations"
_CONTACT_ENDPOINTS = "xor_rev8_contact_endpoints"
_SPATIAL_FLAG = "NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL"
_PADDED_PAIR_FLAG = "NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR"
_MAX_SPATIAL_ROWS = 8
_MIN_SPATIAL_DIGITS = 512
_AUTO_SPATIAL_DIGITS = 16_384
_MIN_CONTACT_TICKS = 32


class XorRev8Term:
    """Issue only the observation demanded from the exact bounded source."""

    def __init__(
        self,
        query: Xor2Rev8TermQuery | Xor3Rev8TermQuery,
        max_nodes: int | None,
        max_entries: int | None,
    ) -> None:
        from number_compiler.api.query_types import Xor2Rev8TermQuery, Xor3Rev8TermQuery

        if type(query) not in (Xor2Rev8TermQuery, Xor3Rev8TermQuery):
            raise TypeError("XOR reversal requires its typed source query")
        if query.seed.bit_length() > query.max_state_bits:
            raise BlockContextBudgetExceeded(
                "XOR reversal seed exceeds --max-state-bits"
            )
        self.query = query
        self._binding = (
            type(query),
            query.seed,
            query.index,
            query.max_fallback_steps,
            query.max_state_bits,
        )
        self._multiplier = 2 if type(query) is Xor2Rev8TermQuery else 3
        self._lock = RLock()
        self.resource_ledger = ResourceLedger(max_nodes, max_entries)
        self._owner = self.resource_ledger.register("xor-rev8-source", "xor_rev8")
        self._scratch = self.resource_ledger.register("xor-rev8-work", "temporary_work")
        self._issued: (
            CartierSource
            | GrowingCartierSource
            | AnchoredXor2Source
            | TranslationSource
            | ContactSource
            | PaddedPairSource
            | PeriodicWidthSource
            | None
        ) = None
        self._issued_binding: tuple[object, ...] | None = None
        self._checked = False
        self._spatial: SpatialOctalWord | None = None
        self._spatial_checked = False
        self._value = query.seed if not query.index or not query.seed else None

    def _check_binding(self) -> None:
        query = self.query
        if self._binding != (
            type(query),
            query.seed,
            query.index,
            query.max_fallback_steps,
            query.max_state_bits,
        ):
            raise ValueError("XOR reversal source binding changed")

    def _source(
        self,
    ) -> (
        CartierSource
        | GrowingCartierSource
        | AnchoredXor2Source
        | TranslationSource
        | ContactSource
        | PaddedPairSource
        | PeriodicWidthSource
        | None
    ):
        if self._checked or self._value is not None:
            if (
                self._issued is not None
                and self._issued.binding() != self._issued_binding
            ):
                raise ValueError("XOR reversal receipt binding changed")
            return self._issued
        seed = self.query.seed
        ledger = self.resource_ledger
        if self._multiplier == 2 and seed in (1, 3):
            from .cartier import CARTIER_ADMISSION_NODES, issue_cartier

            compiled = self.query.index + (seed == 3) > 64
            if compiled:
                with ledger.reservation(self._scratch, nodes=CARTIER_ADMISSION_NODES):
                    cartier = issue_cartier(seed)
            else:
                cartier = issue_cartier(seed, compiled=False)
            if cartier is not None:
                ledger.reserve(self._owner, entries=1, nodes=cartier.retained_nodes)
                if compiled:
                    ledger.bump(
                        _CARTIER_COMPILED_SECTIONS,
                        4 * len(cartier.transitions),
                    )
                self._issued = cartier
        elif (
            self._multiplier == 2
            and self.query.index >= _MIN_CONTACT_TICKS
            and environ.get(_PADDED_PAIR_FLAG) == "1"
        ):
            from .padded_pair import PaddedEntrySource, issue_padded_pair

            width = (seed.bit_length() + 2) // 3
            try:
                with ledger.reservation(self._scratch, nodes=width + 8):
                    padded = issue_padded_pair(
                        seed, self.query.max_state_bits, ledger, scratch=self._scratch
                    )
                if padded is not None:
                    ledger.reserve(self._owner, entries=1, nodes=padded.retained_nodes)
                    try:
                        if isinstance(padded, PaddedEntrySource):
                            ledger.bump(_PADDED_ENTRY_ADMISSIONS)
                    except BaseException:
                        ledger.release(
                            self._owner, entries=1, nodes=padded.retained_nodes
                        )
                        raise
                    self._issued = padded
            except BlockContextBudgetExceeded:
                pass
        elif self._multiplier == 3:
            from .translation import issue_translation

            with ledger.reservation(
                self._scratch, nodes=8 + (seed.bit_length() + 2) // 3
            ):
                translation = issue_translation(seed, ledger)
            if translation is not None:
                ledger.reserve(self._owner, entries=1, nodes=translation.retained_nodes)
                self._issued = translation
            elif (
                self.query.index >= _MIN_CONTACT_TICKS
                or self.query.index > self.query.max_fallback_steps
            ):
                from .periodic_width import issue_periodic_width

                parent = seed >> 3 if seed % 8 == 0 else seed
                if parent.bit_length() + 3 <= self.query.max_state_bits:
                    width = (parent.bit_length() + 2) // 3
                    try:
                        with ledger.reservation(self._scratch, nodes=3 * width + 16):
                            periodic = issue_periodic_width(seed, ledger)
                        if periodic is not None:
                            ledger.reserve(
                                self._owner, entries=1, nodes=periodic.retained_nodes
                            )
                            self._issued = periodic
                    except BlockContextBudgetExceeded:
                        pass
                if self._issued is not None:
                    self._checked = True
                    self._issued_binding = self._issued.binding()
                    return self._issued
                from .contact import issue_contact

                try:
                    contact = issue_contact(
                        seed, self.query.index, ledger, self._scratch
                    )
                    if contact is not None:
                        ledger.reserve(
                            self._owner, entries=1, nodes=contact.retained_nodes
                        )
                        self._issued = contact
                except BlockContextBudgetExceeded:
                    pass
        if (
            self._issued is None
            and self._multiplier == 2
            and self.query.index > self.query.max_fallback_steps
            and not seed & 4
        ):
            from .fixed_chart import issue_fixed_chart

            width = (seed.bit_length() + 2) // 3
            try:
                with ledger.reservation(self._scratch, nodes=width + 8):
                    fixed = issue_fixed_chart(seed, self.query.max_state_bits, ledger)
                    if fixed is not None:
                        ledger.reserve(
                            self._owner, entries=1, nodes=fixed.retained_nodes
                        )
                        try:
                            ledger.bump(_FIXED_CHART_ADMISSIONS)
                        except BaseException:
                            ledger.release(
                                self._owner, entries=1, nodes=fixed.retained_nodes
                            )
                            raise
                        self._issued = fixed
            except BlockContextBudgetExceeded:
                pass
        direct_growth = False
        if (
            self._issued is None
            and self._multiplier == 2
            and self.query.index > self.query.max_fallback_steps
            and seed & 4
        ):
            from .growing_cartier import (
                growing_cartier_admission_nodes,
                issue_growing_cartier,
            )

            width = (seed.bit_length() + 2) // 3
            leading = seed >> (3 * (width - 1))
            if not leading & 2:
                direct_growth = True
                try:
                    with ledger.reservation(
                        self._scratch, nodes=growing_cartier_admission_nodes(width)
                    ):
                        growing = issue_growing_cartier(seed)
                        if growing is not None:
                            ledger.reserve(
                                self._owner, entries=1, nodes=growing.retained_nodes
                            )
                            try:
                                ledger.bump(_GROWING_CARTIER_ADMISSIONS)
                            except BaseException:
                                ledger.release(
                                    self._owner,
                                    entries=1,
                                    nodes=growing.retained_nodes,
                                )
                                raise
                            self._issued = growing
                except BlockContextBudgetExceeded:
                    pass
        if (
            self._issued is None
            and self._multiplier == 2
            and self.query.index > self.query.max_fallback_steps
            and not direct_growth
        ):
            from .anchored_chart import issue_anchored_xor2

            try:
                anchored = issue_anchored_xor2(
                    seed,
                    self.query.max_fallback_steps,
                    self.query.max_state_bits,
                    ledger,
                    self._scratch,
                    self._owner,
                    self.query.index,
                )
                if isinstance(anchored, int):
                    try:
                        ledger.bump(_SHRINKING_CHART_MATERIALIZATIONS)
                    except BaseException:
                        ledger.release(
                            self._owner,
                            entries=1,
                            nodes=max(1, (anchored.bit_length() + 63) // 64),
                        )
                        raise
                    self._value = anchored
                elif anchored is not None:
                    try:
                        ledger.bump(_CHART_ENTRY_ADMISSIONS)
                    except BaseException:
                        ledger.release(
                            self._owner, entries=1, nodes=anchored.retained_nodes
                        )
                        raise
                    self._issued = anchored
            except BlockContextBudgetExceeded:
                pass
        self._checked = True
        if self._issued is not None:
            self._issued_binding = self._issued.binding()
        return self._issued

    def _literal(self) -> int:
        if self._value is not None:
            return self._value
        query, ledger = self.query, self.resource_ledger
        if query.index > query.max_fallback_steps:
            raise BlockContextBudgetExceeded(
                "XOR reversal exceeds --max-fallback-steps"
            )
        value = query.seed
        for _ in range(query.index):
            width = max(1, (value.bit_length() + 2) // 3)
            with ledger.reservation(self._scratch, nodes=2 * width + 8):
                value ^= self._multiplier * reverse_radix_integer(value, 8)
                ledger.bump(_LITERAL_STEPS)
                ledger.bump(_LITERAL_DIGIT_READS, width)
                if value.bit_length() > query.max_state_bits:
                    raise BlockContextBudgetExceeded(
                        "XOR reversal intermediate state exceeds --max-state-bits"
                    )
        ledger.reserve(
            self._owner, entries=1, nodes=max(1, (value.bit_length() + 63) // 64)
        )
        self._value = value
        ledger.bump(_LITERAL_ENDPOINTS)
        return value

    def _spatial_word(self) -> SpatialOctalWord | None:
        if not self._spatial_checked and self._value is None:
            query = self.query
            enable = environ.get(_SPATIAL_FLAG)
            minimum = _MIN_SPATIAL_DIGITS if enable == "1" else _AUTO_SPATIAL_DIGITS
            width = (query.seed.bit_length() + 2) // 3
            if (
                enable != "0"
                and 0 < query.index <= min(query.max_fallback_steps, _MAX_SPATIAL_ROWS)
                and width >= minimum
            ):
                from .spatial_rows import issue_spatial_word

                self._spatial = issue_spatial_word(
                    query.seed,
                    query.index,
                    self._multiplier,
                    query.max_state_bits,
                    self.resource_ledger,
                    self._scratch,
                    automatic=enable != "1",
                )
            self._spatial_checked = True
        return self._spatial

    @property
    def estimated_bit_length(self) -> int:
        with self._lock:
            self._check_binding()
            if self._multiplier == 2 and self.query.seed in (1, 3):
                from .cartier import cartier_bit_length

                return cartier_bit_length(self.query.seed, self.query.index)
            source = self._source()
            if source is not None:
                return max(1, source.bit_length(self.query.index))
            if self._spatial is not None:
                return max(1, self._spatial.bit_length)
            return max(1, self._literal().bit_length())

    def read_digit_band(self, start: int, count: int) -> tuple[int, ...]:
        start = require_integer(start, "digit coordinate", 0)
        count = require_integer(count, "octal band width", 1, MAX_SPATIAL_BAND_DIGITS)
        with self._lock:
            self._check_binding()
            if self._multiplier == 2 and self.query.seed in (1, 3):
                from .cartier import cartier_bit_length

                width = (cartier_bit_length(self.query.seed, self.query.index) + 2) // 3
                if start >= width:
                    with self.resource_ledger.reservation(self._scratch, nodes=count):
                        self.resource_ledger.bump(_ZERO_BAND_DIGITS, count)
                        return (0,) * count
            source = self._source()
            work = 2 * count
            if source is not None and self._multiplier == 2:
                from .anchored_chart import AnchoredXor2Source
                from .cartier import CartierSource
                from .growing_cartier import GrowingCartierSource

                if isinstance(source, CartierSource):
                    work = source.band_nodes(count)
                elif isinstance(source, (AnchoredXor2Source, GrowingCartierSource)):
                    coordinate_bits = self.query.index.bit_length() + start.bit_length()
                    work = source.band_nodes(count, coordinate_bits)
            with self.resource_ledger.reservation(self._scratch, nodes=work):
                if source is not None:
                    return source.band(
                        self.query.index, start, count, self.resource_ledger
                    )
                spatial = self._spatial_word()
                if spatial is not None:
                    return spatial.band(start, count)
                value = self._literal()
                width = (value.bit_length() + 2) // 3
                if start < width:
                    value >>= 3 * start
                    if count < width - start:
                        value &= (1 << (3 * count)) - 1
                else:
                    value = 0
                return tuple((value >> (3 * offset)) & 7 for offset in range(count))

    def read_hermite_band(self, start: int, count: int) -> tuple[int, int]:
        """Read the signed order-two output jet from an issued physical source."""
        from number_compiler.arithmetic.polynomials.primary_jet import (
            primary_jet_pair,
        )

        start = require_integer(start, "digit coordinate", 0)
        count = require_integer(count, "octal band width", 1, MAX_SPATIAL_BAND_DIGITS)
        with self._lock:
            self._check_binding()
            source = self._source()
            if source is not None:
                from .anchored_chart import AnchoredXor2Source
                from .cartier import CartierSource
                from .growing_cartier import GrowingCartierSource

                if (
                    isinstance(source, CartierSource)
                    and source.transitions
                    and count >= 1024
                ):
                    from .cartier_hermite import cartier_hermite

                    try:
                        return cartier_hermite(
                            source,
                            self.query.index,
                            start,
                            count,
                            self.resource_ledger,
                            self._scratch,
                        )
                    except BlockContextBudgetExceeded:
                        # A bounded physical band remains the existing
                        # capacity fallback, not an unbounded temporal sweep.
                        pass
                if count >= 128:
                    from .source_hermite import source_hermite

                    try:
                        direct = source_hermite(
                            source,
                            self.query.index,
                            start,
                            count,
                            self.resource_ledger,
                            self._scratch,
                        )
                    except BlockContextBudgetExceeded:
                        direct = None
                    if direct is not None:
                        return direct
                nodes = (
                    source.band_nodes(count)
                    if isinstance(source, CartierSource)
                    else 2 * count
                )
                if isinstance(source, (AnchoredXor2Source, GrowingCartierSource)):
                    coordinate_bits = self.query.index.bit_length() + start.bit_length()
                    nodes = source.band_nodes(count, coordinate_bits)
                with self.resource_ledger.reservation(self._scratch, nodes=nodes + 24):
                    digits = source.band(
                        self.query.index, start, count, self.resource_ledger
                    )
                    return primary_jet_pair(digits, 16)
            if self.query.index == 0 or self.query.seed == 0:
                assert self._value is not None
                with self.resource_ledger.reservation(
                    self._scratch, nodes=2 * count + 24
                ):
                    width = (self._value.bit_length() + 2) // 3
                    value = self._value >> (3 * start) if start < width else 0
                    digits = tuple((value >> (3 * i)) & 7 for i in range(count))
                    return primary_jet_pair(digits, 16)
            spatial = self._spatial_word()
            if spatial is None:
                raise BlockContextBudgetExceeded(
                    "octal Hermite band has no source-issued spatial action"
                )
            from .spatial_hermite import spatial_hermite

            return spatial_hermite(spatial, start, count)

    def materialize(self, *, max_bits: int) -> int:
        with self._lock:
            width = self.estimated_bit_length
            if width > max_bits:
                raise BudgetExhausted(f"output exceeds --max-output-bits ({max_bits})")
            if width > self.query.max_state_bits:
                raise BlockContextBudgetExceeded(
                    "XOR reversal output exceeds --max-state-bits"
                )
            if self._value is not None:
                return self._value
            digits = (width + 2) // 3
            with self.resource_ledger.reservation(self._scratch, nodes=digits):
                if self._spatial is not None:
                    return self._spatial.value()
                from .periodic_width import PeriodicWidthSource
                from .translation import TranslationSource

                source = self._source()
                if isinstance(source, TranslationSource):
                    return source.value(self.query.index, self.resource_ledger)
                if isinstance(source, PeriodicWidthSource):
                    return source.value(self.query.index, self.resource_ledger)
                result = value_from_lsd_digits(
                    (
                        digit
                        for start in range(0, digits, MAX_SPATIAL_BAND_DIGITS)
                        for digit in self.read_digit_band(
                            start, min(MAX_SPATIAL_BAND_DIGITS, digits - start)
                        )
                    ),
                    8,
                )
                if self._multiplier == 2:
                    from .cartier import CartierSource
                    from .growing_cartier import GrowingCartierSource

                    self.resource_ledger.bump(
                        _CARTIER_ENDPOINTS
                        if isinstance(source, (CartierSource, GrowingCartierSource))
                        else _PADDED_PAIR_ENDPOINTS
                    )
                else:
                    self.resource_ledger.bump(_CONTACT_ENDPOINTS)
                return result
