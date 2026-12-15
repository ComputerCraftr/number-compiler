"""Local Newton/upper-zeta contraction of squarefree Boolean coefficients.

The source owner supplies local value tables, not complete suffix functions.
Local Newton modes are evaluated by a weighted zeta transform at each
Cauchy coordinate. Inclusion-exclusion on the original shared source axes
implements their union constraint without an expanded copy/OR graph.
This is the integral identity [x^S] prod f_i in R[x]/(x^2-x).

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

    def support_points(self, work: TensorWork) -> tuple[int, ...]:
        """Charge and select the nonzero entries of this local relation."""
        work.charge(1 + len(self.values))
        return tuple(i for i, value in enumerate(self.values) if value)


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


def _parallel_source_quotient(
    factors: list[TensorFactor],
    work: TensorWork,
) -> list[TensorFactor] | None:
    """Identify parallel/complementary formal coordinates on local support.

    Two bits with the same (or complementary) nonzero-support signature
    are linked on every live assignment of that factor. Their parity-DSU
    quotient is therefore a bijective substitution in the global sum.
    It is not a merge based on equal populations or observed phase words.
    Apply only to the actual evaluated factors, not to an unevaluated
    Cauchy deformation whose support could change at another point.
    """
    parents: dict[int, int] = {}
    parity: dict[int, int] = {}
    sizes: dict[int, int] = {}
    masks: dict[tuple[int, int], int] = {}

    def find(axis: int) -> tuple[int, int]:
        if axis not in parents:
            return axis, 0
        root, flip = axis, 0
        while parents[root] != root:
            work.charge(1)
            flip ^= parity[root]
            root = parents[root]
        return root, flip

    def join(a: int, b: int, flip: int) -> bool:
        for axis in (a, b):
            if axis not in parents:
                parents[axis] = axis
                parity[axis] = 0
                sizes[axis] = 1
        ra, pa = find(a)
        rb, pb = find(b)
        if ra == rb:
            return pa ^ pb == flip
        if sizes[ra] < sizes[rb]:
            ra, rb = rb, ra
        parents[rb] = ra
        parity[rb] = pa ^ pb ^ flip
        sizes[ra] += sizes[rb]
        return True

    for row in factors:
        width = len(row.scope)
        if width < 2:
            continue
        work.charge(len(row.values) + width * (1 + (len(row.values) + 63) // 64))
        live = pack_binary_table(tuple(int(bool(v)) for v in row.values))
        if not live:
            return None
        signatures: dict[int, tuple[int, int]] = {}
        for axis, wire in enumerate(row.scope):
            high = live & ~_zero_axis(width, axis, masks)
            if high == 0 or high == live:
                continue  # fixed bits have their own source propagation
            low = live ^ high
            signature = min(high, low)
            flip = int(high != signature)
            previous = signatures.get(signature)
            if previous is None:
                signatures[signature] = wire, flip
            elif not join(wire, previous[0], flip ^ previous[1]):
                return None
    if not parents:
        return factors
    result: list[TensorFactor] = []
    for row in factors:
        work.charge(1 + len(row.scope))
        labels = tuple(find(axis) for axis in row.scope)
        scope = tuple(dict.fromkeys(root for root, _ in labels))
        if scope == row.scope and not any(flip for _, flip in labels):
            result.append(row)
            continue
        positions = tuple((scope.index(root), flip) for root, flip in labels)
        work.table(len(scope), (1 << len(scope)) * (1 + len(positions)))
        values = tuple(
            row.values[
                sum(
                    (((m >> pos) & 1) ^ flip) << i
                    for i, (pos, flip) in enumerate(positions)
                )
            ]
            for m in range(1 << len(scope))
        )
        result.append(TensorFactor(scope, values))
    return result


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
    # On small, genuinely coupled source graphs, minimum-width alone can
    # strand a separator even though a legal elimination exists. Min-fill
    # scores count missing edges in the next separator. Maintain the actual
    # primal graph and invalidate all scores touched by newly created edges.
    # Large sparse chains keep the cheaper incidence-only scheduler.
    use_fill = 32 <= len(incidence) <= 256 and any(len(s) >= 5 for s in scopes)
    adjacency: dict[int, set[int]] = {}
    if use_fill:
        adjacency = {axis: set() for axis in incidence}
        for scope in active.values():
            work.charge(len(scope) ** 2)
            for axis in scope:
                adjacency[axis].update(v for v in scope if v != axis)
    queue: list[tuple[bool, int, int, int, int]] = []
    revisions: dict[int, int] = {}

    def schedule(axis: int) -> None:
        if use_fill:
            neighbours = adjacency[axis]
            width = 1 + len(neighbours)
            work.charge(1 + len(neighbours) ** 2)
            fill = sum(len(neighbours - adjacency[v] - {v}) for v in neighbours) // 2
        else:
            ids = incidence[axis]
            work.charge(1 + sum(len(active[i]) for i in ids))
            width = len({wire for i in ids for wire in active[i]})
            fill = 0
        version = revisions.get(axis, 0) + 1
        revisions[axis] = version
        work.charge(1 + len(queue).bit_length())
        heappush(queue, (width > work.max_width, fill, width, axis, version))

    for axis in incidence:
        schedule(axis)
    steps: list[_EliminationStep] = []
    while incidence:
        work.charge(1 + len(queue).bit_length())
        _, _, width, axis, version = heappop(queue)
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
        if use_fill:
            neighbours = adjacency.pop(axis)
            affected = neighbours.copy()
            # An edge inserted between two neighbours also changes the
            # fill score of any variable adjacent to both of them.
            for wire in neighbours:
                work.charge(1 + len(adjacency[wire]) + len(neighbours))
                affected.update(adjacency[wire])
                adjacency[wire].discard(axis)
                adjacency[wire].update(neighbours - {wire})
            affected.discard(axis)
        else:
            affected = set(union[1:])
        for wire in affected:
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
    # Explicit signs on every source axis cancel inclusion-exclusion.
    # Preserve the narrow weighted Cauchy receiver; contract a certified
    # functional Boolean support on its independent inlet instead.
    if len(axes) >= 32 and any(len(f.scope) >= 5 for f in factors):
        sign_axes: set[int] = set()
        support: list[BooleanFactor] = []
        for factor in factors:
            work.charge(1 + len(factor.values))
            if (
                len(factor.scope) == 1
                and factor.values == (-1, 1)
                and factor.scope[0] in selected
                and factor.scope[0] not in sign_axes
            ):
                sign_axes.add(factor.scope[0])
            elif (
                all(v in (0, 1) for v in factor.values)
                and set(factor.scope) <= selected
            ):
                support.append(factor)
            else:
                break
        else:
            if sign_axes == selected:
                from .affine_support import contract_affine_support
                from .functional_support import contract_unique_extension

                value = contract_unique_extension(tuple(support), axes, work)
                if value is None:
                    value = contract_affine_support(tuple(support), axes, work)
                if value is not None:
                    return LucasTensorReadout(
                        value % prime**precision,
                        len(axes),
                        sum(len(f.scope) for f in factors),
                        0,
                        0,
                        work.used,
                        work.peak,
                    )
    rows: list[TensorFactor] = []
    floors: list[int] = []
    signs: list[int] = []
    upper = 0
    remaining = set(axes)
    for factor in factors:
        row = _newton(factor, selected, work)
        degrees = [mask.bit_count() for mask, v in enumerate(row.values) if v]
        if not degrees:
            return LucasTensorReadout(0, None, 0, 0, 0, work.used, work.peak)
        floors.append(min(degrees))
        upper += max(degrees)
        # Assign each inclusion-exclusion sign to exactly one local factor.
        # The signs are source-axis labels, not Newton copy coordinates.
        signs.append(
            sum(1 << j for j, axis in enumerate(row.scope) if axis in remaining)
        )
        remaining.difference_update(row.scope)
        rows.append(row)
    row_floor = sum(floors)
    lower = max(row_floor, len(axes))
    if lower > upper or remaining:
        return LucasTensorReadout(0, None, upper, 0, 0, work.used, work.peak)

    # At every deformation coordinate w, the weighted local zeta table
    # f_i(w*x)/w**floor_i is a factor on the ORIGINAL source variables.
    # Summing with (-1)**(n-|x|) selects precisely the union of all axes:
    #   sum_x sign(x) prod_i sum_{m subset x} a_i[m] w**(|m|-floor_i)
    #       = w**(lower-row_floor) G(w).
    # Thus no copy/OR wires are needed, even at interpolation points.
    # If there is a residual common factor, use unit nodes so division
    # is exact in the receiving ring without increasing binary precision.
    delta = lower - row_floor
    schedule: EliminationPlan | None = None

    def evaluate(w: int, modulus: int) -> tuple[int, ...]:
        nonlocal schedule
        limbs = max(1, (modulus.bit_length() + 63) // 64)
        network: list[TensorFactor] = []
        for row, floor, sign in zip(rows, floors, signs, strict=True):
            width = len(row.scope)
            work.table(width, len(row.values) * (width + 3) * limbs)
            powers = [1]
            for _ in range(width - floor):
                powers.append(powers[-1] * w % modulus)
            values = [
                v * powers[mask.bit_count() - floor] % modulus if v else 0
                for mask, v in enumerate(row.values)
            ]
            # Upper evaluation on the Boolean subset lattice, using local
            # zeta transforms only (not the ambient polynomial).
            for axis in range(width):
                bit = 1 << axis
                for mask in range(len(values)):
                    if mask & bit:
                        values[mask] = (values[mask] + values[mask ^ bit]) % modulus
            if modulus != 2 and sign:
                parity = sign.bit_count() & 1
                for mask in range(len(values)):
                    if ((mask & sign).bit_count() & 1) != parity:
                        values[mask] = -values[mask] % modulus
            network.append(TensorFactor(row.scope, tuple(values)))
        if upper - lower > 3:
            reduced = _parallel_source_quotient(network, work)
            if reduced is None:
                return (0,)
            network = reduced
        if schedule is None:
            schedule = schedule_elimination(tuple(f.scope for f in network), work)
        value = eliminate_scheduled(network, modulus, work, schedule)
        if delta and w != 1:
            work.charge((1 + delta.bit_length()) * limbs * limbs)
            value = value * pow(pow(w, delta, modulus), -1, modulus) % modulus
        return (value,)

    values, evaluations, lift = contract_normalized(
        lower,
        upper,
        prime,
        precision,
        evaluate,
        work.charge,
        unit_nodes=bool(delta),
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

    The signed top-Newton identity equals the ordinary sum-product on
    the original value factors. Eliminate directly in those coordinates:
    the sign factors, duplicated Newton axes, and OR wires are not needed
    for a support count. This uses exactly len(axes)+1 bits, including
    the full face. Auxiliary variables are counted too; a physical count
    needs a unique-extension source proof. A direct count uses zero
    interpolation evaluations and no deformation-support certificate.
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
    work = TensorWork(max_work, max_width)
    work.charge(len(axes) + len(factors))
    from .affine_support import contract_affine_support
    from .functional_support import contract_unique_extension

    direct = contract_unique_extension(factors, axes, work)
    if direct is None:
        direct = contract_affine_support(factors, axes, work)
    if direct is not None:
        return LucasTensorReadout(direct, None, len(axes), 0, 0, work.used, work.peak)
    # Propagate source-fixed axes before separator planning. A factor
    # whose support fixes a bit is a local theorem about every extension.
    # Substitution is exact and removes the variable rather than creating
    # an equality-copy wire. This is important for guarded carry networks.
    active = {i: TensorFactor(f.scope, f.values) for i, f in enumerate(factors)}
    incidence: dict[int, set[int]] = {}
    fixed: dict[int, int] = {}
    for i, factor in active.items():
        work.charge(1 + len(factor.scope))
        for axis in factor.scope:
            incidence.setdefault(axis, set()).add(i)
    pending = list(active)
    scheduled = set(active)

    def zero() -> LucasTensorReadout:
        return LucasTensorReadout(0, None, len(axes), 0, 0, work.used, work.peak)

    while pending:
        i = pending.pop()
        scheduled.remove(i)
        row = active[i]
        work.charge(len(row.values) + len(row.scope) + 1)
        known = tuple((j, fixed[v]) for j, v in enumerate(row.scope) if v in fixed)
        if known:
            unknown = tuple(j for j, v in enumerate(row.scope) if v not in fixed)
            scope = tuple(row.scope[j] for j in unknown)
            base = sum(bit << j for j, bit in known)
            work.table(len(scope), (1 << len(scope)) * (1 + len(scope)))
            values = tuple(
                row.values[
                    base | sum(((m >> k) & 1) << j for k, j in enumerate(unknown))
                ]
                for m in range(1 << len(scope))
            )
            for j, _ in known:
                incidence[row.scope[j]].remove(i)
            row = active[i] = TensorFactor(scope, values)
        union = 0
        intersection = (1 << len(row.scope)) - 1
        live = 0
        for mask, value in enumerate(row.values):
            if value:
                live += 1
                union |= mask
                intersection &= mask
        if not live:
            return zero()
        if live == len(row.values):
            del active[i]
            for axis in row.scope:
                incidence[axis].remove(i)
            continue
        for j, axis in enumerate(row.scope):
            bit = 1 << j
            if union & bit and not intersection & bit:
                continue
            value = int(bool(intersection & bit))
            if axis in fixed and fixed[axis] != value:
                return zero()
            fixed[axis] = value
            work.charge(1 + len(incidence[axis]))
            for target in incidence[axis]:
                if target not in scheduled:
                    scheduled.add(target)
                    pending.append(target)
    rows = list(active.values())
    used = {axis for row in rows for axis in row.scope}
    # Original incident axes determine independent free dimensions. Aliases
    # are dependent variables, so do not count them again as free factors.
    reduced = _parallel_source_quotient(rows, work)
    if reduced is None:
        return zero()
    rows = reduced
    for row in rows:
        work.table(len(row.scope), len(row.values))
    plan = schedule_elimination(tuple(row.scope for row in rows), work)
    # Count only the incident axes in the tensor. Each omitted free axis
    # contributes one independent factor two to the exact unsigned sum.
    modulus = 1 << (1 + len({axis for row in rows for axis in row.scope}))
    value = eliminate_scheduled(rows, modulus, work, plan)
    work.charge(1 + (len(axes) + 64) // 64)
    value <<= len(axes) - len(used) - len(fixed)
    if value > 1 << len(axes):
        raise ArithmeticError("Boolean support exceeds its admitted face")
    return LucasTensorReadout(
        value,
        None,
        len(axes),
        0,
        0,
        work.used,
        work.peak,
        work.packed,
    )
