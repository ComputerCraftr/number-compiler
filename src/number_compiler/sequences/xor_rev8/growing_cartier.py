"""Cartier band coefficients for a source with a permanent octal birth."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import packed_octal_digits
from number_compiler.resources.ledger import ResourceLedger

from .cartier import SectionPolynomial, compile_cartier_sections

# L=(a,b,c) is units first and R=(d,e,f) is leading first. Each lane
# persists (L) or shifts (R). The other term is the following cycle edge.
_DIAGONAL_SHIFT = (0, 0, 0, 1, 1, 1)
_NEXT_LANE = (4, 5, 3, 1, 2, 0)
_EDGE_SHIFT = (1, 1, 0, 0, 0, 1)
_STATE_COUNT = 69
_ROOT_COUNT = 22
_HIGH_SECTIONS = "xor_rev8_growing_cartier_high_sections"
_KERNEL_BLOCKS = "xor_rev8_growing_cartier_kernel_blocks"
_CONVOLUTIONS = "xor_rev8_growing_cartier_convolutions"


_GROWING_CARTIER_BOUNDARY_CLASSES = "xor_rev8_growing_cartier_boundary_classes"
_GROWING_CARTIER_BOUNDARY_ROWS = "xor_rev8_growing_cartier_boundary_rows"


def growing_cartier_admission_nodes(width: int) -> int:
    """Charge six inlet planes and the finite numerator graph."""
    return 8192 + 12 * width


def _multiply_binomial(
    terms: set[tuple[int, int]], spatial_shift: int
) -> set[tuple[int, int]]:
    return terms ^ {(t + 1, p + spatial_shift) for t, p in terms}


def _numerators() -> tuple[tuple[SectionPolynomial, ...], tuple[tuple[int, int], ...]]:
    denominator = {(0, 0)}
    for shift in _DIAGONAL_SHIFT:
        denominator = _multiply_binomial(denominator, shift)
    denominator ^= {(6, 3)}
    columns: list[SectionPolynomial] = [()] * 36
    for input_lane in range(6):
        visiting = input_lane
        walked: set[int] = set()
        spatial = 0
        for time in range(6):
            walked.add(visiting)
            numerator = {(time, spatial)}
            for lane, shift in enumerate(_DIAGONAL_SHIFT):
                if lane not in walked:
                    numerator = _multiply_binomial(numerator, shift)
            columns[6 * visiting + input_lane] = tuple(
                (t, p, 1) for t, p in sorted(numerator)
            )
            spatial += _EDGE_SHIFT[visiting]
            visiting = _NEXT_LANE[visiting]
    return tuple(columns), tuple(sorted(denominator))


@dataclass(frozen=True, slots=True)
class GrowingCartierSource:
    """Six initial planes and the spatially aligned kernel of their action."""

    seed: int
    width: int
    reversed_planes: tuple[int, ...]
    roots: tuple[int, ...]
    transitions: tuple[tuple[int, int, int, int], ...]
    outputs: tuple[int, ...]

    def binding(self) -> tuple[object, ...]:
        return (
            self.seed,
            self.width,
            self.reversed_planes,
            self.roots,
            self.transitions,
            self.outputs,
        )

    @property
    def retained_nodes(self) -> int:
        return 6 * _STATE_COUNT + len(self.roots) + 6 * self.width + 16

    def bit_length(self, index: int) -> int:
        if not index:
            return self.seed.bit_length()
        return 3 * (self.width + index - 1) + 1

    def band_nodes(self, count: int, coordinate_bits: int = 0) -> int:
        # The two interleaving levels overlap at one aligned block. Only
        # kernel clips, not full low-bit blocks, survive to convolution.
        return 256 * (self.width + count) + coordinate_bits + 16384

    def receiving_inlets(self) -> tuple[tuple[tuple[int, int], ...], ...]:
        """Equal kernel actions share a single XOR inlet, before convolution.

        Position labels remain in the packed planes. Only kernels with the
        same authenticated root may be merged; population equality is not
        a sufficient identity for an ordered coefficient read.
        """
        result: list[tuple[tuple[int, int], ...]] = []
        for output in range(3):
            grouped: dict[int, int] = {}
            for lane, inlet in enumerate(self.reversed_planes):
                root = self.roots[6 * output + lane]
                grouped[root] = grouped.get(root, 0) ^ inlet
            result.append(
                tuple((root, inlet) for root, inlet in grouped.items() if inlet)
            )
        return tuple(result)

    def _aligned_kernel(
        self,
        time: int,
        block: int,
        low_bits: int,
        ledger: ResourceLedger,
        needed: tuple[int, ...],
    ) -> dict[int, bytes]:
        # Restrict the receiving section to its demanded roots. Then quotient
        # the high-conditioned boundary by exact ordered child responses,
        # before constructing any byte-spaced coefficient block.
        layers = [set(needed)]
        for level in range(low_bits):
            bit = 2 * ((time >> level) & 1)
            layers.append(
                {
                    self.transitions[state][bit + side]
                    for state in layers[-1]
                    for side in (0, 1)
                }
            )
        high_time = time >> low_bits
        high_position = block
        terminal = tuple(sorted(layers[-1]))
        states = bytes(terminal)
        tables = tuple(
            bytes(
                [row[bit] for row in self.transitions]
                + [0] * (256 - len(self.transitions))
            )
            for bit in range(4)
        )
        levels = 0
        while high_time or high_position:
            bit = 2 * (high_time & 1) + (high_position & 1)
            states = states.translate(tables[bit])
            high_time >>= 1
            high_position >>= 1
            levels += 1
        ledger.bump(_HIGH_SECTIONS, levels * len(states))

        labels = {
            i: self.outputs[state] for i, state in zip(terminal, states, strict=True)
        }
        words = {label: bytes((label,)) for label in set(labels.values())}
        classes = len(words)
        expanded = len(labels)
        # This is the finite partition refinement on the requested source
        # chart. An ordered pair of child classes identifies its entire
        # interleaved word; equal child responses are built only once.
        for level in range(low_bits - 1, -1, -1):
            bit = 2 * ((time >> level) & 1)
            following: dict[int, bytes] = {}
            interner: dict[tuple[int, int], int] = {}
            next_labels: dict[int, int] = {}
            for state in sorted(layers[level]):
                row = self.transitions[state]
                pair = labels[row[bit]], labels[row[bit + 1]]
                key = interner.get(pair)
                if key is None:
                    key = len(interner)
                    interner[pair] = key
                    even, odd = words[pair[0]], words[pair[1]]
                    interleaved = bytearray(2 * len(even))
                    interleaved[::2] = even
                    interleaved[1::2] = odd
                    following[key] = bytes(interleaved)
                next_labels[state] = key
            classes += len(following)
            expanded += len(next_labels)
            labels, words = next_labels, following
        ledger.bump(_KERNEL_BLOCKS)
        ledger.bump(_GROWING_CARTIER_BOUNDARY_CLASSES, classes)
        ledger.bump(_GROWING_CARTIER_BOUNDARY_ROWS, expanded)
        return {root: words[labels[root]] for root in needed}

    def coefficient_kernels(
        self,
        index: int,
        start: int,
        active: int,
        ledger: ResourceLedger,
        needed: tuple[int, ...] | None = None,
    ) -> dict[int, int]:
        """Clipped byte-spaced kernels on the same guarded source graph."""
        if active < 1 or start < 0 or index < 0 or start + active > self.width + index:
            raise ValueError("growing Cartier kernel leaves its source aperture")
        origin = start - self.width + 1
        lo, hi = max(0, origin), start + active
        low_bits = (hi - lo - 1).bit_length()
        block_width = 1 << low_bits
        if needed is None:
            needed = tuple(dict.fromkeys(self.roots[:18]))
        elif len(set(needed)) != len(needed) or any(
            root not in self.roots[:18] for root in needed
        ):
            raise ValueError("foreign growing Cartier receiving root")
        if not needed:
            return {}
        coefficients = dict.fromkeys(needed, 0)
        for block in range(lo // block_width, (hi - 1) // block_width + 1):
            words = self._aligned_kernel(index, block, low_bits, ledger, needed)
            edge = block * block_width
            begin, end = max(lo, edge), min(hi, edge + block_width)
            for root in needed:
                word = words[root][begin - edge : end - edge]
                coefficients[root] |= int.from_bytes(word, "little") << (
                    8 * (begin - origin)
                )
            del words
        return coefficients

    def receiving_kernels(
        self, index: int, start: int, active: int, ledger: ResourceLedger
    ) -> tuple[tuple[tuple[tuple[int, int], ...], ...], dict[int, int]]:
        """Use the same demanded inlet partition for digits and signed jets."""
        grouped = self.receiving_inlets()
        needed = tuple(dict.fromkeys(root for lanes in grouped for root, _ in lanes))
        return grouped, self.coefficient_kernels(index, start, active, ledger, needed)

    def band(
        self, index: int, start: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...]:
        require_integer(index, "index", 0)
        require_integer(start, "digit coordinate", 0)
        require_integer(count, "digit-band width", 1, 4096)
        if type(ledger) is not ResourceLedger:
            raise ValueError("growing Cartier demand needs its resource ledger")
        active = min(count, max(0, self.width + index - start))
        if not active:
            return (0,) * count
        grouped, coefficients = self.receiving_kernels(index, start, active, ledger)

        digits = [0] * count
        for output_lane, lanes in enumerate(grouped):
            for root, inlet in lanes:
                kernel = coefficients[root]
                for offset in range(active):
                    parity = ((kernel >> (8 * offset)) & inlet).bit_count() & 1
                    digits[offset] ^= parity << output_lane
                ledger.bump(_CONVOLUTIONS, active)
        return tuple(digits)


def issue_growing_cartier(seed: int) -> GrowingCartierSource | None:
    """Admit a physical initial width and both ports of the growth guard."""
    require_integer(seed, "octal seed", 0)
    if not seed & 4:
        return None
    width = (seed.bit_length() + 2) // 3
    leading = seed >> (3 * (width - 1))
    if leading & 2:
        return None
    digits = packed_octal_digits(seed)
    planes = tuple(
        int.from_bytes(bytes((digit >> bit) & 1 for digit in ordered), "little")
        for ordered in (digits[::-1], digits)
        for bit in range(3)
    )
    numerators, denominator = _numerators()
    transitions, outputs, roots = compile_cartier_sections(
        numerators, denominator, _STATE_COUNT
    )
    if len(set(roots)) != _ROOT_COUNT or len(outputs) != _STATE_COUNT:
        raise ArithmeticError(
            "growing Cartier graph did not close under its checked roots"
        )
    return GrowingCartierSource(seed, width, planes, roots, transitions, outputs)
