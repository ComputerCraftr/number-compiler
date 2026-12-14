"""Local Newton/upper-zeta contraction of squarefree Boolean coefficients.

The source owner supplies local value tables, not complete suffix functions.
A wire is a Boolean Newton mode. Equal source axes are joined by upper-zeta
OR tensors, factored into ternary relations. This is the integral identity
[x^S] prod f_i in R[x]/(x^2-x), not ordinary polynomial convolution.

Only the explicitly bounded separator tables are constructed. Narrow support
uses the existing normalized Cauchy plan; broad support uses exact variable
elimination at w=1. Neither path constructs the ambient ANF or enumerates
source assignments. This does not prove an unrestricted width bound or
source closure for an arbitrary temporal recurrence.
"""

from __future__ import annotations

from dataclasses import dataclass
from heapq import heappop, heappush

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded

from .pointed_cauchy import contract_normalized


@dataclass(frozen=True, slots=True)
class BooleanFactor:
    """Exact value table on distinct axes, first axis in the least bit."""

    scope: tuple[int, ...]
    values: tuple[int, ...]

    def __post_init__(self) -> None:
        if (
            type(self.scope) is not tuple
            or len(self.scope) > 16
            or any(type(axis) is not int or axis < 0 for axis in self.scope)
            or len(set(self.scope)) != len(self.scope)
            or type(self.values) is not tuple
            or len(self.values) != 1 << len(self.scope)
            or any(
                type(value) is not int or value.bit_length() > 4097
                for value in self.values
            )
        ):
            raise ValueError("invalid local Boolean factor")


@dataclass(frozen=True, slots=True)
class LucasTensorReadout:
    value: int
    lower: int | None
    upper: int
    evaluations: int
    precision_lift: int
    work: int
    max_separator: int
    packed_eliminations: int = 0


class TensorWork:
    def __init__(self, limit: int, max_width: int) -> None:
        if type(limit) is not int or not 0 <= limit <= 100_000_000:
            raise ValueError("invalid Lucas tensor work budget")
        if type(max_width) is not int or not 1 <= max_width <= 16:
            raise ValueError("invalid Lucas tensor separator bound")
        self.limit = limit
        self.used = 0
        self.max_width = max_width
        self.peak = 0
        self.packed = 0

    def charge(self, units: int) -> None:
        if type(units) is not int or units < 0:
            raise ValueError("Lucas tensor work charge must be nonnegative")
        if self.used + units > self.limit:
            raise BlockContextBudgetExceeded("Lucas tensor work budget exceeded")
        self.used += units

    def table(self, width: int, cells: int) -> None:
        if width > self.max_width:
            raise BlockContextBudgetExceeded("Lucas tensor separator bound exceeded")
        self.charge(cells)
        self.peak = max(self.peak, width)


@dataclass(frozen=True, slots=True)
class TensorFactor:
    scope: tuple[int, ...]
    values: tuple[int, ...]


def _project(mask: int, positions: tuple[int, ...]) -> int:
    return sum(((mask >> pos) & 1) << i for i, pos in enumerate(positions))


def _newton(factor: BooleanFactor, axes: set[int], work: TensorWork) -> TensorFactor:
    # Puncture excluded source axes at zero BEFORE doing finite differences.
    positions = tuple(i for i, axis in enumerate(factor.scope) if axis in axes)
    scope = tuple(factor.scope[i] for i in positions)
    n = 1 << len(scope)
    work.charge(len(factor.values))
    limbs = max(1, (max(v.bit_length() for v in factor.values) + len(scope) + 63) // 64)
    work.table(len(scope), n * (len(scope) + 1) * limbs)
    values = [
        factor.values[sum(((mask >> j) & 1) << pos for j, pos in enumerate(positions))]
        for mask in range(n)
    ]
    for j in range(len(scope)):
        bit = 1 << j
        for mask in range(n):
            if mask & bit:
                values[mask] -= values[mask ^ bit]
    return TensorFactor(scope, tuple(values))


def _zero_axis(width: int, axis: int, masks: dict[tuple[int, int], int]) -> int:
    key = width, axis
    value = masks.get(key)
    if value is None:
        value = ((1 << (1 << width)) - 1) // ((1 << (1 << axis)) + 1)
        masks[key] = value
    return value


def pack_binary_table(values: tuple[int, ...]) -> int:
    return int.from_bytes(
        bytes(
            sum((v & 1) << j for j, v in enumerate(values[i : i + 8]))
            for i in range(0, len(values), 8)
        ),
        "little",
    )


def unpack_binary_table(word: int, length: int) -> tuple[int, ...]:
    data = word.to_bytes((length + 7) // 8, "little")
    return tuple((data[i >> 3] >> (i & 7)) & 1 for i in range(length))


def lift_binary_table(
    word: int,
    positions: tuple[int, ...],
    width: int,
    masks: dict[tuple[int, int], int],
) -> int:
    """Relabel and broadcast a packed local GF(2) factor by axis permutations."""
    order = list(positions)
    size = len(order)
    # Put local axes in union order without visiting their assignments.
    for i in range(1, size):
        j = i
        while j and order[j - 1] > order[j]:
            lo = _zero_axis(size, j - 1, masks)
            hi = _zero_axis(size, j, masks)
            up, down = word & ~lo & hi, word & lo & ~hi
            shift = 1 << (j - 1)
            word ^= up ^ down ^ (up << shift) ^ (down >> shift)
            order[j - 1], order[j] = order[j], order[j - 1]
            j -= 1
    for axis in range(width):
        if axis in positions:
            continue
        # Insert a vacant binary axis, then broadcast across its two sheets.
        for j in range(size - 1, axis - 1, -1):
            high = word & ~_zero_axis(size + 1, j, masks)
            word = (word ^ high) | (high << (1 << j))
        word |= word << (1 << axis)
        size += 1
    return word


def _packed_eliminate(
    local: tuple[TensorFactor, ...],
    projections: tuple[tuple[int, ...], ...],
    width: int,
    masks: dict[tuple[int, int], int],
    work: TensorWork,
) -> tuple[int, ...]:
    """Multiply local truth tables and XOR the two sheets over their inlet."""
    cells = 1 << width
    limbs = max(1, (cells + 63) // 64)
    # Charge packing, the output table, and the bounded local bit permutations.
    # For <=6 wires every Boolean plane fits in one 64-bit word.
    work.table(
        width,
        (cells >> 1)
        + sum(len(f.values) for f in local)
        + limbs * (len(local) * (4 * width * width + 2) + 4 * width),
    )
    combined = (1 << cells) - 1
    for factor, projection in zip(local, projections, strict=True):
        combined &= lift_binary_table(
            pack_binary_table(factor.values), projection, width, masks
        )
        if not combined:
            break
    # Axis zero is the eliminated wire. Pull both sheets into the common inlet.
    word = (combined ^ (combined >> 1)) & _zero_axis(width, 0, masks)
    for axis in range(1, width):
        high = word & ~_zero_axis(width, axis, masks)
        word = (word ^ high) | (high >> (1 << (axis - 1)))
    work.packed += 1
    return unpack_binary_table(word, cells >> 1)


@dataclass(frozen=True, slots=True)
class EliminationPlan:
    scopes: tuple[tuple[int, ...], ...]
    steps: tuple[_EliminationStep, ...]


@dataclass(frozen=True, slots=True)
class _EliminationStep:
    inputs: tuple[int, ...]
    output: int
    union: tuple[int, ...]
    projections: tuple[tuple[int, ...], ...]


def schedule_elimination(
    scopes: tuple[tuple[int, ...], ...], work: TensorWork
) -> EliminationPlan:
    """Plan once for the source topology, without retaining coefficient values."""
    active: dict[int, tuple[int, ...]] = {}
    incidence: dict[int, set[int]] = {}
    next_id = 0

    def insert(scope: tuple[int, ...]) -> None:
        nonlocal next_id
        if not scope:
            return
        active[next_id] = scope
        for axis in scope:
            incidence.setdefault(axis, set()).add(next_id)
        next_id += 1

    for scope in scopes:
        work.charge(1 + len(scope))
        insert(scope)
    queue: list[tuple[int, int, int]] = []
    revisions: dict[int, int] = {}

    def schedule(axis: int) -> None:
        ids = incidence[axis]
        work.charge(1 + sum(len(active[i]) for i in ids))
        width = len({wire for i in ids for wire in active[i]})
        version = revisions.get(axis, 0) + 1
        revisions[axis] = version
        work.charge(1 + len(queue).bit_length())
        heappush(queue, (width, axis, version))

    for axis in incidence:
        schedule(axis)
    steps: list[_EliminationStep] = []
    while incidence:
        work.charge(1 + len(queue).bit_length())
        width, axis, version = heappop(queue)
        if axis not in incidence or revisions[axis] != version:
            continue
        if width > work.max_width:
            raise BlockContextBudgetExceeded("Lucas tensor separator bound exceeded")
        ids = tuple(sorted(incidence[axis]))
        local = tuple(active[i] for i in ids)
        union = (axis,) + tuple(sorted({v for scope in local for v in scope} - {axis}))
        positions = {v: i for i, v in enumerate(union)}
        projections = tuple(tuple(positions[v] for v in scope) for scope in local)
        work.charge(1 + len(ids) + len(union) + sum(map(len, projections)))
        for index, scope in zip(ids, local, strict=True):
            del active[index]
            for wire in scope:
                incidence[wire].remove(index)
                if not incidence[wire]:
                    del incidence[wire]
        output = next_id
        insert(union[1:])
        steps.append(_EliminationStep(ids, output, union, projections))
        for wire in union[1:]:
            if wire in incidence:
                schedule(wire)
    return EliminationPlan(scopes, tuple(steps))


def eliminate_scheduled(
    factors: list[TensorFactor],
    modulus: int,
    work: TensorWork,
    plan: EliminationPlan,
) -> int:
    """Evaluate a topology-bound schedule with this request's factor values."""
    work.charge(1 + sum(len(f.scope) for f in factors))
    if tuple(f.scope for f in factors) != plan.scopes:
        raise ValueError("Lucas tensor schedule does not match factor topology")
    active: dict[int, TensorFactor] = {}
    scalar = 1
    next_id = 0
    for factor in factors:
        if factor.scope:
            active[next_id] = factor
            next_id += 1
        else:
            scalar = scalar * factor.values[0] % modulus
    limbs = max(1, (modulus.bit_length() + 63) // 64)
    masks: dict[tuple[int, int], int] = {}
    for step in plan.steps:
        if not scalar:
            break
        local = tuple(active.pop(i) for i in step.inputs)
        width = len(step.union)
        if modulus == 2:
            output = _packed_eliminate(local, step.projections, width, masks, work)
        else:
            work.table(
                width, (1 << width) * (1 + sum(1 + len(f.scope) for f in local)) * limbs
            )
            values: list[int] = []
            for mask in range(1 << (width - 1)):
                total = 0
                for bit in (0, 1):
                    term = 1
                    for factor, projection in zip(local, step.projections, strict=True):
                        term = (
                            term
                            * factor.values[_project((mask << 1) | bit, projection)]
                            % modulus
                        )
                        if not term:
                            break
                    total += term
                values.append(total % modulus)
            output = tuple(values)
        if len(step.union) == 1:
            scalar = scalar * output[0] % modulus
        else:
            active[step.output] = TensorFactor(step.union[1:], output)
    return scalar


def contract_lucas_coefficient(
    factors: tuple[BooleanFactor, ...],
    axes: tuple[int, ...],
    *,
    prime: int = 2,
    precision: int = 1,
    max_work: int = 1_000_000,
    max_width: int = 12,
) -> LucasTensorReadout:
    """Read [prod(axes)] prod(factors) in the Boolean quotient.

    The coefficient is in Z/(prime**precision). Axes absent from the request
    are evaluated at zero. The owner must authenticate its factors; this
    routine is an exact arithmetic receiver, not a source admission oracle.
    Work/capacity refusal is explicit, never a partial coefficient or zero.
    """
    if (
        type(axes) is not tuple
        or len(axes) > 4096
        or any(type(axis) is not int or axis < 0 for axis in axes)
        or len(set(axes)) != len(axes)
        or type(factors) is not tuple
        or any(type(f) is not BooleanFactor for f in factors)
        or type(prime) is not int
        or prime not in (2, 3, 5)
        or type(precision) is not int
        or not 1 <= precision <= 4097
    ):
        raise ValueError("invalid Lucas tensor demand")
    work = TensorWork(max_work, max_width)
    work.charge(len(axes) + len(factors))
    selected = set(axes)
    rows: list[TensorFactor] = []
    floors: list[int] = []
    upper = 0
    wires: dict[int, list[int]] = {axis: [] for axis in axes}
    next_wire = 0
    for factor in factors:
        row = _newton(factor, selected, work)
        degrees = [mask.bit_count() for mask, v in enumerate(row.values) if v]
        if not degrees:
            return LucasTensorReadout(0, None, 0, 0, 0, work.used, work.peak)
        floors.append(min(degrees))
        upper += max(degrees)
        local = tuple(range(next_wire, next_wire + len(row.scope)))
        for axis, wire in zip(row.scope, local, strict=True):
            wires[axis].append(wire)
        next_wire += len(local)
        rows.append(TensorFactor(local, row.values))
    row_floor = sum(floors)
    lower = max(row_floor, len(axes))
    if lower > upper or any(not items for items in wires.values()):
        return LucasTensorReadout(0, None, upper, 0, 0, work.used, work.peak)

    schedule: EliminationPlan | None = None

    def evaluate(w: int, modulus: int) -> tuple[int, ...]:
        nonlocal schedule
        # Normalize exactly once. If row floors are tighter, puncture there;
        # otherwise remove one occupied mode per source axis in its OR chain.
        row_normalized = row_floor >= len(axes)
        limbs = max(1, (modulus.bit_length() + 63) // 64)
        network: list[TensorFactor] = []
        for row, floor in zip(rows, floors, strict=True):
            work.charge(len(row.values) * (len(row.scope) + 1) * limbs)
            if row_normalized:
                table = tuple(
                    v * pow(w, mask.bit_count() - floor, modulus) % modulus if v else 0
                    for mask, v in enumerate(row.values)
                )
            else:
                table = tuple(v % modulus for v in row.values)
            network.append(TensorFactor(row.scope, table))
        auxiliary = next_wire
        for copies in wires.values():
            # Upper-zeta of (-1, +1) on equal source bits is precisely OR.
            # An OR chain weighs only repeated occupied copies if punctured
            # here, or is unweighted if rows already own the normalization.
            if len(copies) == 1:
                work.charge(2)
                network.append(TensorFactor((copies[0],), (0, 1)))
                continue
            previous = copies[0]
            for wire in copies[1:]:
                work.table(3, 8 * limbs)
                output = auxiliary
                auxiliary += 1
                table = tuple(
                    ((w if a and b and not row_normalized else 1) % modulus)
                    if c == (a | b)
                    else 0
                    for c in (0, 1)
                    for b in (0, 1)
                    for a in (0, 1)
                )
                network.append(TensorFactor((previous, wire, output), table))
                previous = output
            network.append(TensorFactor((previous,), (0, 1)))
        if schedule is None:
            schedule = schedule_elimination(tuple(f.scope for f in network), work)
        return (eliminate_scheduled(network, modulus, work, schedule),)

    values, evaluations, lift = contract_normalized(
        lower,
        upper,
        prime,
        precision,
        evaluate,
        work.charge,
    )
    (value,) = values
    return LucasTensorReadout(
        value, lower, upper, evaluations, lift, work.used, work.peak, work.packed
    )


def packed_phase_coefficient(
    horizon: int, required: int, forbidden: int, period: int
) -> int:
    """Packed GF(2) finite-transfer specialization of the Lucas tensor.

    On free source bits, upper-zeta of the all-one selector is (0,1).
    Thus every surviving Newton mode is the top mode: a singleton aperture.
    The normalized contraction applies L xor H at each free bit, keeping
    full/clipped covectors jointly. Fixed axes are punctured at the inlet.
    Bits in the result label residues, not occurrences or temporal ranks.
    """
    if (
        any(type(v) is not int or v < 0 for v in (horizon, required, forbidden))
        or max(horizon.bit_length(), required.bit_length(), forbidden.bit_length())
        > 4096
        or required & forbidden
        or type(period) is not int
        or not 1 <= period <= 36
    ):
        raise ValueError("invalid packed Lucas phase demand")
    if required >= horizon:
        return 0
    bound = horizon - required
    free = ((1 << (bound - 1).bit_length()) - 1) & ~(required | forbidden)
    mask = (1 << period) - 1

    def rotate(value: int, amount: int) -> int:
        return ((value << amount) | (value >> (period - amount))) & mask

    full, prefix, previous = 1, 0, 0
    while free:
        bit = free & -free
        level = bit.bit_length() - 1
        free ^= bit
        if (bound >> previous) & ((1 << (level - previous)) - 1):
            prefix = full
        shift = pow(2, level, period)
        if bound & bit:
            prefix = full ^ rotate(prefix, shift)
        full ^= rotate(full, shift)
        previous = level + 1
    if bound >> previous:
        prefix = full
    return rotate(prefix, required % period)


def count_boolean_support(
    factors: tuple[BooleanFactor, ...],
    axes: tuple[int, ...],
    *,
    max_work: int = 1_000_000,
    max_width: int = 12,
) -> LucasTensorReadout:
    """Exact support count, not an inference from a vanishing GF(2) coefficient.

    For Boolean guards, multiply by the sign factor (2x-1) on every
    free axis. The top Newton coefficient is then the unsigned sum of
    the original guard. The count fits in len(axes)+1 bits, including
    when every assignment is admitted. Auxiliary variables are counted
    too; a physical count needs a unique-extension source proof.
    """
    if (
        type(axes) is not tuple
        or len(axes) > 4096
        or any(type(axis) is not int or axis < 0 for axis in axes)
        or len(set(axes)) != len(axes)
        or type(factors) is not tuple
    ):
        raise ValueError("invalid Boolean support demand")
    selected = set(axes)
    if any(
        type(factor) is not BooleanFactor
        or any(v not in (0, 1) for v in factor.values)
        or any(axis not in selected for axis in factor.scope)
        for factor in factors
    ):
        raise ValueError("support count requires Boolean factors on the declared axes")
    signs = tuple(BooleanFactor((axis,), (-1, 1)) for axis in axes)
    return contract_lucas_coefficient(
        factors + signs,
        axes,
        prime=2,
        precision=len(axes) + 1,
        max_work=max_work,
        max_width=max_width,
    )
