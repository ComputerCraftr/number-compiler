"""Bounded literal joint rail/driver checks, not formal orbit proofs."""

from collections import deque
from dataclasses import dataclass

from devtools.verification.rail_scanner import MISSING, RailScan, scan_rails
from number_compiler.arithmetic.contracts.block_effect import normalized_digit


@dataclass(frozen=True)
class Fixture:
    seed: int
    rail: str
    cut: int
    period: int
    tick: int
    physical_width: int
    aperture_width: int
    aperture: str
    nodes: int
    edges: int
    feedback: int
    demand: int
    sharp: tuple[int, int]
    split_half: tuple[int, int]
    split_third: tuple[int, int]
    witness_digits: tuple[tuple[int, int], ...] | None = None
    negative_witness: tuple[int, int, int] | None = None
    sheets: int = 2


FIXTURES = (
    Fixture(
        37,
        "far",
        481,
        1536,
        11045,
        5523,
        21,
        "482633451655933881714",
        13614,
        15964,
        2350,
        3,
        (11044, 12580),
        (11444, 12212),
        (11045, 11557),
    ),
    Fixture(
        37,
        "near",
        188,
        1152,
        3181,
        1591,
        21,
        "957178453121627004889",
        14238,
        16698,
        2460,
        2,
        (3180, 4332),
        (3575, 4151),
        (3183, 3567),
    ),
    Fixture(
        12,
        "far",
        108,
        576,
        1576,
        790,
        14,
        "51025908126575",
        5540,
        6497,
        957,
        1,
        (1575, 2151),
        (1666, 1954),
        (1578, 1770),
    ),
    Fixture(
        12,
        "far",
        759,
        1152,
        16649,
        8326,
        18,
        "461369878292639101",
        11713,
        13730,
        2017,
        1,
        (16648, 17800),
        (16858, 17434),
        (16649, 17033),
    ),
    Fixture(
        12,
        "near",
        382,
        864,
        8394,
        4198,
        13,
        "4850937831347",
        4924,
        5770,
        846,
        0,
        (8393, 9257),
        (8429, 8861),
        (8394, 8682),
    ),
)


NEW_FIXTURES = (
    Fixture(
        97,
        "far",
        157,
        384,
        3450,
        1728,
        10,
        "9387339847",
        5740,
        6726,
        986,
        3,
        (3449, 3833),
        (3480, 3672),
        (3450, 3578),
        ((6, 8), (2, 3), (9, 3)),
        (3672, 2, 3),
    ),
    Fixture(
        97,
        "far",
        158,
        768,
        3522,
        1764,
        17,
        "55323918476595404",
        5533,
        6485,
        952,
        3,
        (3521, 4289),
        (3892, 4276),
        (3522, 3778),
        ((7, 5), (3, 2), (5, 1)),
        (4276, 3, 2),
    ),
)

DEEP_FIXTURES = (
    Fixture(
        97,
        "far",
        1625,
        1536,
        40054,
        20030,
        18,
        "845671210325905709",
        15939,
        18684,
        2745,
        3,
        (40053, 41589),
        (40088, 40856),
        (40054, 40566),
        ((2, 1), (1, 0), (8, 3)),
        (40088, 0, 1),
    ),
    Fixture(
        12,
        "near",
        1981,
        1728,
        52251,
        26127,
        16,
        "0521627367969663",
        17135,
        20089,
        2954,
        0,
        (52250, 53978),
        (52917, 53781),
        (52251, 52827),
        ((2, 0), (0, 1), (0, 8)),
        (52917, 1, 0),
    ),
)


PHYSICAL_FIXTURES = (
    Fixture(
        196,
        "far",
        151,
        384,
        3005,
        1501,
        10,
        "7932135535",
        5036,
        5901,
        865,
        1,
        (3004, 3388),
        (3058, 3250),
        (3005, 3133),
        ((8, 3), (1, 0), (7, 3)),
        (3058, 0, 1),
    ),
    Fixture(
        196,
        "far",
        152,
        768,
        3016,
        1506,
        17,
        "57460729375309445",
        5658,
        6630,
        972,
        1,
        (3015, 3783),
        (3274, 3658),
        (3016, 3272),
        ((8, 6), (1, 0), (5, 0)),
        (3658, 1, 0),
    ),
    Fixture(
        97,
        "near",
        400,
        1728,
        10644,
        5324,
        23,
        "07325020918568138307517",
        16194,
        18994,
        2800,
        2,
        (10321, 12049),
        (10644, 11508),
        (10887, 11463),
        ((0, 5), (0, 7), (9, 8)),
        (10887, 8, 9),
        sheets=3,
    ),
)


def _step(digit: int, inlet: int) -> int:
    return normalized_digit(2 * digit, int(inlet >= 5), 10)


def rail_row(digits: bytes, right: bool, inlet: int) -> bytes:
    other = digits[1:] + bytes([inlet]) if right else bytes([inlet]) + digits[:-1]
    return bytes(map(_step, digits, other))


def rail_growth(seed: int, tick: int) -> bool:
    return tick % 4 in ((0, 1) if seed in (37, 97) else (2, 3))


def advance_rail_aperture(
    f: Fixture, tick: int, last: int, ap: bytes, exterior: int
) -> bytes:
    right = (tick % 2 == 0) == (f.rail == "near")
    if not right:
        return rail_row(ap, False, last)
    if rail_growth(f.seed, tick):
        return bytes([_step(last, ap[0])]) + rail_row(ap, True, 0)[:-1]
    return rail_row(ap, True, exterior)


def rail_prefix_image(f: Fixture, tick: int, prefix: bytes, feedback: int) -> bytes:
    right = (tick % 2 == 0) == (f.rail == "near")
    if not right:
        return rail_row(prefix, False, 0)
    if rail_growth(f.seed, tick):
        return bytes([1]) + rail_row(prefix, True, 0)[:-1]
    return rail_row(prefix, True, feedback)


def rail_driver(
    f: Fixture, scan: RailScan, width: int
) -> tuple[list[bytes], list[tuple[bool, bool]], bytes, bytes]:
    if type(width) is not int or width < 1 or width > f.aperture_width:
        raise ValueError("invalid aperture width")
    if scan.seed != f.seed or scan.ticks < f.tick + f.period:
        raise ValueError("incomplete scan")
    if scan.widths is None:
        raise ValueError("physical widths were not recorded")
    base, offsets = {
        37: (7, (0, 1, 2, 2)),
        12: (1, (2, 2, 2, 3)),
        97: (3, (2, 3, 4, 4)),
        196: (10, (-2, -1, -1, -1)),
    }[f.seed]
    for tick in range(base, scan.ticks + 1):
        if scan.width_at(tick) != 2 * (tick // 4) + offsets[tick % 4]:
            raise ValueError(f"physical width law mismatch at {tick}")
    if scan.width_at(f.tick) != f.physical_width:
        raise ValueError("literal physical width mismatch")
    rails = scan.near if f.rail == "near" else scan.far
    for i, (left, right) in enumerate((f.sharp, f.split_half, f.split_third)):
        digits = (rails[f.cut][left], rails[f.cut][right])
        if digits[0] == digits[1] or (
            f.witness_digits is not None and digits != f.witness_digits[i]
        ):
            raise ValueError(f"witness mismatch at {left}, {right}: {digits}")

    def word(t: int, size: int) -> bytes:
        result = bytes(rails[c][t] for c in range(1, size + 1))
        if MISSING in result:
            raise ValueError("missing physical digit")
        return result

    if len(word(f.tick, f.cut + width - 1)) != f.cut + width - 1:
        raise ValueError("missing entry")
    table = [word(f.tick + p, f.cut - 1) for p in range(f.period)]
    if f.sheets not in (2, 3) or f.period % f.sheets:
        raise ValueError("invalid driver sheet count")
    pitch = f.period // f.sheets
    if table[pitch:] != table[:-pitch]:
        raise ValueError("literal prefix does not repeat at driver period")
    if f.sharp[1] != f.sharp[0] + f.period or not 0 <= f.sharp[0] < f.tick:
        raise ValueError("invalid onset witness")
    for start in range(f.sharp[0] + 1, f.tick):
        if rails[f.cut][start] != rails[f.cut][start + f.period]:
            raise ValueError(f"onset bridge mismatch at {start}")
    if word(f.tick + f.period, f.cut - 1) != table[0]:
        raise ValueError("literal prefix phase wrap mismatch")
    # Prove the driver step once per slot. Its sole dependency on the
    # aperture is the threshold bit, checked for every reachable state below.
    ports: list[tuple[bool, bool]] = []
    for phase, prefix in enumerate(table[:pitch]):
        tick = f.tick + phase
        expected = table[(phase + 1) % pitch]
        low = rail_prefix_image(f, tick, prefix, 0)
        high = rail_prefix_image(f, tick, prefix, 5)
        if (low != high) != (tick % 4 == f.demand):
            raise ValueError(f"feedback demand mismatch at phase {phase}")
        ports.append((low == expected, high == expected))
    if pitch % 4:
        raise ValueError("driver pitch changes carry orientation")
    outputs = bytes(rails[f.cut][f.tick + p] for p in range(f.period))
    aperture = word(f.tick, f.cut + width - 1)[f.cut - 1 :]
    if width == f.aperture_width and "".join(map(str, aperture)) != f.aperture:
        raise ValueError("literal entry aperture mismatch")
    return table[:pitch], ports, outputs, aperture


def check(
    f: Fixture, scan: RailScan, width: int, *, max_nodes: int = 100_000
) -> dict[str, int]:
    if type(max_nodes) is not int or max_nodes < 1:
        raise ValueError("graph node budget must be positive")
    table, ports, outputs, aperture = rail_driver(f, scan, width)
    pitch = len(table)
    pending = deque([(0, aperture)])
    seen = set(pending)
    edges = feedback = 0
    while pending:
        phase, ap = pending.popleft()
        if ap[0] != outputs[phase]:
            raise ValueError(
                f"ambiguous output phase {phase} tick {f.tick + phase}: "
                f"{ap[0]} vs {outputs[phase]}"
            )
        tick = f.tick + phase
        prefix = table[phase % pitch]
        targets: set[tuple[int, bytes]] = set()
        if not ports[phase % pitch][int(ap[0] >= 5)]:
            raise ValueError(f"prefix mismatch phase {phase}")
        for exterior in (0, 5):
            next_ap = advance_rail_aperture(f, tick, prefix[-1], ap, exterior)
            targets.add(((phase + 1) % f.period, next_ap))
        edges += len(targets)
        feedback += int(tick % 4 == f.demand)
        for target in targets:
            if target not in seen:
                if len(seen) >= max_nodes:
                    raise ValueError("graph node budget exceeded")
                seen.add(target)
                pending.append(target)
    return {"nodes": len(seen), "edges": edges, "feedback": feedback}


def scan_fixture(
    f: Fixture, *, max_digit_ops: int = 200_000_000, max_trace_bytes: int = 40_000_000
) -> RailScan:
    return scan_rails(
        f.seed,
        f.tick + f.period,
        tuple(range(1, f.cut + f.aperture_width)),
        max_digit_ops=max_digit_ops,
        max_trace_bytes=max_trace_bytes,
        record_widths=True,
    )
