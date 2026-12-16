"""Sparse finite range join on two identical prefix banks and one short suffix."""

from __future__ import annotations

from dataclasses import dataclass
from sys import getsizeof

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded

from .mahler_split_window import FiniteWord, bounded_word_capacity, finite_words


@dataclass(frozen=True, slots=True)
class SuffixRange:
    split: int
    seeds: tuple[int, ...]
    positive_count: int
    setup_branches: int
    last_nodes: int
    last_candidates: int
    retained_bytes: int


def _prefixes(k: int, limit: int) -> tuple[list[FiniteWord], int]:
    """Splice two short source guards, charging every attempted ordered join."""
    a = k // 2
    b = k - a
    size, branches = bounded_word_capacity(k, a, limit)
    left, _ = finite_words(a, size)
    right = left if a == b else finite_words(b, size)[0]
    setup = branches + len(left) * len(right)
    if setup > limit:
        raise BlockContextBudgetExceeded("split setup exceeds --max-observer-terms")
    gain = 3**b
    words: list[FiniteWord] = []
    for x in left:
        scaled = gain * x.upper
        base = gain * x.innovation
        for y in right:
            offset = y.innovation << a
            upper = min(scaled - 2 * offset, y.upper << a)
            if upper > 0:
                words.append(FiniteWord(base + offset, upper))
    return words, setup


def sparse_shape(bits: int, depth: int) -> tuple[int, int]:
    # A mask contains at most 4096 bits. Its rotations preserve all low bits.
    k = min(28, (depth - 10) // 2)
    s = depth - 2 * k
    if not (1 <= k <= bits <= 2 * k and 10 <= s <= 12):
        raise BlockContextBudgetExceeded("unsupported sparse Mahler range")
    return k, s


def sparse_nodes(bits: int, depth: int, limit: int) -> int:
    """Bound two bucket entries and one shared record per possible splice."""
    k, s = sparse_shape(bits, depth)
    cap, _ = bounded_word_capacity(k, k // 2, limit)
    suffix, _ = bounded_word_capacity(2 * s, s, limit)
    # Include both dictionaries, prefix words, masks and suffix temporaries.
    return (
        256
        + cap * cap * (160 + ((1 << s) // 64))
        + 128 * suffix
        + (k + 1) * (64 + (1 << s) // 64)
    )


def suffix_range(
    bits: int, depth: int, *, limit: int, outputs: int, count_only: bool = False
) -> SuffixRange:
    """Enumerate L,R,S of lengths k,k,s with one shared bank for L and R.

    The seed is U - 2^k v modulo 2^depth, where U = -C_L/3^k and
    v = (3^s C_R + 2^k C_S)/3^depth. The suffix translates only the top
    s bits of v. A seed fits if v's high bucket equals U's or its cyclic
    predecessor and the exact low comparison succeeds. Every live suffix
    visits a nonempty bucket. Charge one range node per rotation and one
    per inspected pair, including failed low comparisons and strict ties.
    """
    k, s = sparse_shape(bits, depth)
    if not (1 <= limit <= 1_000_000 and outputs >= 0):
        raise BlockContextBudgetExceeded("unsupported sparse Mahler range")
    words, setup = _prefixes(k, limit)
    size, branches = bounded_word_capacity(2 * s, s, limit)
    if setup + branches + 2 * len(words) > limit:
        raise BlockContextBudgetExceeded("split setup exceeds --max-observer-terms")
    suffix, _ = finite_words(s, size)
    outlets = {w.upper for w in words}
    # Charge each left index record once, including both adjacent bucket links.
    setup += branches + len(suffix) * len(outlets) + len(words)
    if setup + len(words) > limit:
        raise BlockContextBudgetExceeded("split setup exceeds --max-observer-terms")

    modulus = 1 << depth
    inverse = pow(3, -depth, modulus)
    left_factor = -pow(3, -k, modulus)
    gain = 3 ** (depth - k)
    group = 2 * k - bits
    group_mask = (1 << group) - 1
    bucket_mask = (1 << (depth - bits)) - 1
    occupancy: dict[int, int] = {}
    buckets: dict[int, list[tuple[int, int]]] = {}
    payload = getsizeof(words)
    for word in words:
        u = (left_factor * word.innovation) % modulus
        p = u >> bits
        entry = (u, (gain * word.upper - 1) >> (k + 1))
        # One record, two references. Include the shared record only once.
        payload += (
            getsizeof(word)
            + getsizeof(word.innovation)
            + getsizeof(word.upper)
            + getsizeof(entry)
            + getsizeof(u)
            + getsizeof(entry[1])
        )
        for bucket in (p, (p - 1) & bucket_mask):
            buckets.setdefault(bucket, []).append(entry)
            key = bucket & group_mask
            occupancy[key] = occupancy.get(key, 0) | (1 << (bucket >> group))

    period = 1 << s
    top_mask = period - 1
    full_mask = (1 << period) - 1
    shift_gain = 3**s
    offsets = {
        (word.innovation * inverse) & top_mask: word.innovation for word in suffix
    }
    if len(offsets) != len(suffix):
        raise ArithmeticError("non-injective fractional suffix")
    allowed = {
        upper: sum(
            1 << d for d, c in offsets.items() if (c << (k + 1)) < shift_gain * upper
        )
        for upper in outlets
    }
    del suffix, outlets
    retained = (
        payload
        + getsizeof(buckets)
        + sum(getsizeof(key) + getsizeof(items) for key, items in buckets.items())
        + sum(
            getsizeof(table)
            + sum(getsizeof(key) + getsizeof(val) for key, val in table.items())
            for table in (occupancy, offsets, allowed)
        )
    )
    nodes = candidates = 0
    seeds: list[int] | None = None if count_only else []
    positive_count = 0
    for word in words:
        nodes += 1
        if setup + nodes > limit:
            raise BlockContextBudgetExceeded("Mahler range node budget exceeded")
        base = shift_gain * word.innovation
        residue = (base * inverse) & ((1 << (depth - k)) - 1)
        group_key = (residue >> (bits - k)) & group_mask
        top = residue >> k
        mask = allowed[word.upper]
        live = (
            ((mask << top) | (mask >> (period - top)))
            & full_mask
            & occupancy.get(group_key, 0)
        )
        while live:
            target = (live & -live).bit_length() - 1
            live &= live - 1
            innovation = base + (offsets[(target - top) & top_mask] << k)
            v = (residue & ((1 << k) - 1)) | (target << k)
            for u, cutoff in buckets[(target << group) | group_key]:
                nodes += 1
                if setup + nodes > limit:
                    raise BlockContextBudgetExceeded(
                        "Mahler range node budget exceeded"
                    )
                seed = (u - (v << k)) % modulus
                if seed >= 1 << bits or innovation > cutoff:
                    continue
                candidates += 1
                if seed:
                    positive_count += 1
                    if seeds is None:
                        continue
                    if len(seeds) >= outputs:
                        raise BlockContextBudgetExceeded(
                            "Mahler candidate budget exceeded (--max-output-bits)"
                        )
                    seeds.append(seed)
    if seeds is not None:
        seeds.sort()
    return SuffixRange(
        k,
        tuple(seeds) if seeds is not None else (),
        positive_count,
        setup,
        nodes,
        candidates,
        retained,
    )
