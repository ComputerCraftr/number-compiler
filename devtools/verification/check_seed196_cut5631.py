"""Tracked, ZIP-free development check for seed 196 at cut 5,631.

NOT seed-entry authority and NOT a runtime release export. This script replays
literal ``2 * reverse_10`` evolution from seed 196 to tick 180,000 + 8 * 576
using a small inline C11 helper compiled in a temporary directory, then checks:
- the 9-state edge-graph closure (births ``1, 0, 0, 1``, no edge trimming),
- the 576-block fixed-prefix + overlapping triple guard through index 5,639,
- the maximal-divisor period splits at 192 and 288 blocks at index 5,630
  (one-based cut 5,631).
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import tempfile
from collections import deque
from collections.abc import Iterator
from functools import cache
from pathlib import Path

from devtools.runs import run_reported
from number_compiler.sequences.double_reverse.parent_relative_rails import (
    relative_cell_with_carry,
)

_WIDTH = 5670
_START = 180_000
_BLOCKS = 576
_LEFT = 5626
_RIGHT = 5664

_REPLAY_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { CAP = 100000, W = 5670, START = 180000 };

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const int blocks = atoi(argv[1]);
    FILE *out = fopen(argv[2], "wb");
    if (!out || blocks < 1) return 2;
    unsigned char *a = calloc(CAP, 1);
    unsigned char *b = calloc(CAP, 1);
    if (!a || !b) return 3;
    a[0] = 6; a[1] = 9; a[2] = 1;
    int width = 3;
    const int limit = START + 4 * blocks;
    unsigned char slice[W];
    for (int t = 0; t < limit; ++t) {
        if (t == START) {
            fprintf(stderr, "anchor=%d width=%d low=%d%d high=%d%d\n",
                    t, width, a[0], a[1], a[width - 1], a[width - 2]);
        }
        if (t >= START) {
            if (width < W) return 4;
            if ((t - START) % 2 == 0) {
                memcpy(slice, a, W);
            } else {
                for (int i = 0; i < W; ++i) slice[i] = a[width - 1 - i];
            }
            if (fwrite(slice, 1, W, out) != W) return 5;
        }
        int carry = 0;
        for (int i = 0; i < width; ++i) {
            int val = 2 * a[width - 1 - i] + carry;
            b[i] = (unsigned char)(val % 10);
            carry = val / 10;
        }
        if (carry) {
            if (width >= CAP) return 6;
            b[width++] = (unsigned char)carry;
        }
        while (width > 1 && b[width - 1] == 0) --width;
        unsigned char *tmp = a; a = b; b = tmp;
    }
    fclose(out);
    free(a);
    free(b);
    return 0;
}
"""


def _carry(digit: int, inlet: int) -> int:
    return (2 * digit + int(inlet >= 5)) % 10


@cache
def _four_tick_cell(word: tuple[int, ...]) -> int:
    for _ in range(2):
        word = tuple(
            relative_cell_with_carry(a, b, int(c >= 5))
            for a, b, c in zip(word, word[1:], word[2:], strict=False)
        )
    return word[0]


@cache
def _phase_read(word: tuple[int, ...]) -> tuple[int, int, int, int]:
    h, i, j, k, _ = word
    y0, y1, y2 = _carry(h, i), _carry(i, j), _carry(j, k)
    z0, z1 = _carry(y1, y0), _carry(y2, y1)
    return (j, y1, z0, _carry(z0, z1))


def _advance(
    guard: list[set[tuple[int, ...]]], left: bytes
) -> list[set[tuple[int, ...]]]:
    all_digits = range(10)
    maps: list[dict[tuple[int, ...], set[int]]] = []
    size = len(guard)
    for words in guard:
        ext: dict[tuple[int, ...], set[int]] = {}
        for row in words:
            for idx, digit in enumerate(row):
                ext.setdefault(row[:idx], set()).add(digit)
        maps.append(ext)
    result: list[set[tuple[int, ...]]] = []
    for col in range(size):
        span = min(3, size - col)
        lo = col - 3
        hi = col + span + 1

        def windows(
            start: int = lo,
            lo_bound: int = lo,
            hi_bound: int = hi,
        ) -> Iterator[tuple[int, ...]]:
            stack: list[tuple[int, tuple[int, ...]]] = [(start, ())]
            while stack:
                pos, word = stack.pop()
                if pos == hi_bound:
                    yield word
                    continue
                if pos < 0:
                    allowed: set[int] | tuple[int, ...] = (left[pos],)
                else:
                    first = max(0, lo_bound)
                    pool = set(all_digits)
                    for src in range(max(first, pos - 2), min(pos + 1, size)):
                        offset = pos - src
                        if offset < min(3, size - src):
                            pool &= maps[src].get(
                                word[src - lo_bound : src - lo_bound + offset], set()
                            )
                    allowed = pool
                for digit in allowed:
                    stack.append((pos + 1, (*word, digit)))

        result.append(
            {
                tuple(_four_tick_cell(win[k : k + 5]) for k in range(span))
                for win in windows()
            }
        )
    return result


def _check_edge_graph(anchor_line: str) -> None:
    fields = dict(part.split("=", 1) for part in anchor_line.strip().split())
    if int(fields["anchor"]) != _START or int(fields["width"]) != 89_998:
        raise AssertionError(f"unexpected anchor geometry: {anchor_line}")
    low, high = fields["low"], fields["high"]
    edge = (0, int(high[0]), int(high[1]), int(low[1]), int(low[0]))
    queue: deque[tuple[int, int, int, int, int]] = deque([edge])
    seen: set[tuple[int, int, int, int, int]] = {edge}
    while queue:
        phase, h0, h1, l1, l0 = queue.popleft()
        birth = int(l0 >= 5)
        if not h0 or not l0 or birth != int(phase in (0, 3)):
            raise AssertionError(f"edge invariant failed at {(phase, h0, h1, l1, l0)}")
        for l2 in range(10):
            top = (1, _carry(l0, l1)) if birth else (_carry(l0, l1), _carry(l1, l2))
            nxt = ((phase + 1) % 4, top[0], top[1], _carry(h1, h0), _carry(h0, 0))
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    if len(seen) != 9:
        raise AssertionError(f"expected 9 edge states, got {len(seen)}")
    print(f"universal edge graph: {len(seen)} states; anchor={edge}", flush=True)


def run_check(*, cc: str | None = None) -> None:
    compiler = cc or os.environ.get("CC") or shutil.which("cc")
    if not compiler:
        raise RuntimeError("a C compiler is required for the seed-196 replay check")
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch)
        source = root / "replay.c"
        binary = root / "replay"
        trace = root / "trace.bin"
        source.write_text(_REPLAY_C, encoding="ascii")
        subprocess.run(
            [
                compiler,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(source),
                "-o",
                str(binary),
            ],
            check=True,
        )
        completed = subprocess.run(
            [str(binary), str(2 * _BLOCKS), str(trace)],
            check=True,
            capture_output=True,
            text=True,
        )
        _check_edge_graph(completed.stderr)
        data = trace.read_bytes()
    stride = 4 * _WIDTH
    if len(data) != 2 * _BLOCKS * stride:
        raise AssertionError("unexpected trace byte length")

    def phase_row(block: int, phase: int) -> bytes:
        offset = block * stride + phase * _WIDTH
        return data[offset : offset + _WIDTH]

    anchors = [phase_row(block, 0) for block in range(_BLOCKS)]
    if phase_row(_BLOCKS, 0)[:_LEFT] != anchors[0][:_LEFT]:
        raise AssertionError("fixed prefix failed to return")
    for block, anchor in enumerate(anchors):
        nxt = phase_row(block + 1, 0)
        p1, p2, p3 = phase_row(block, 1), phase_row(block, 2), phase_row(block, 3)
        # The first reversal inserts a leading 1. At the units end
        # there is no incoming carry on either even phase.
        if p1[0] != 1:
            raise AssertionError(f"missing leading birth at block={block}")
        for col in range(3):
            if (
                p1[col + 1] != _carry(anchor[col], anchor[col + 1])
                or p2[col] != _carry(p1[col], p1[col - 1] if col else 0)
                or p3[col] != _carry(p2[col], p2[col + 1])
                or nxt[col] != _carry(p3[col], p3[col - 1] if col else 0)
            ):
                raise AssertionError(f"edge mismatch at block={block} col={col}")
        for col in range(3, _LEFT - 1):
            if _four_tick_cell(tuple(anchor[col - 3 : col + 2])) != nxt[col]:
                raise AssertionError(f"prefix mismatch at block={block} col={col}")
            if _phase_read(tuple(anchor[col - 2 : col + 3])) != (
                anchor[col],
                p1[col],
                p2[col],
                p3[col],
            ):
                raise AssertionError(f"phase read mismatch at block={block} col={col}")

    entry = [
        {tuple(anchors[0][_LEFT + i : min(_LEFT + i + 3, _RIGHT)])}
        for i in range(_RIGHT - _LEFT)
    ]
    for iteration in range(8):
        guard = entry
        for row in anchors:
            guard = _advance(guard, row[_LEFT - 3 : _LEFT])
        if any(not words for words in guard):
            raise AssertionError("empty reachable guard")
        if all(after <= before for before, after in zip(entry, guard, strict=True)):
            print(f"guard closed in {iteration + 1} pass(es)", flush=True)
            break
        entry = [before | after for before, after in zip(entry, guard, strict=True)]
    else:
        raise RuntimeError("seed-196 guard closure failed")

    guard = entry
    for block, row in enumerate(anchors):
        target = anchors[(block + 1) % _BLOCKS]
        seam = {_four_tick_cell((*row[_LEFT - 4 : _LEFT], w[0])) for w in guard[0]}
        if seam != {target[_LEFT - 1]}:
            raise AssertionError(f"seam mismatch at block={block}: {seam}")
        # A five-digit window is admitted only if all three overlapping
        # triples are in the current guard. This overapproximates every
        # compatible full exterior and checks every emitted phase.
        center = 5630 - _LEFT
        emitted = {
            _phase_read((*first, middle[2], last[2]))
            for first in guard[center - 2]
            for middle in guard[center - 1]
            if first[1:] == middle[:2]
            for last in guard[center]
            if middle[1:] == last[:2]
        }
        expected = tuple(phase_row(block, phase)[5630] for phase in range(4))
        if emitted != {expected}:
            raise AssertionError(f"guard phase mismatch at block={block}: {emitted}")
        guard = _advance(guard, row[_LEFT - 3 : _LEFT])

    cut_col = 5630
    reads = [tuple(phase_row(b, p)[cut_col] for p in range(4)) for b in range(_BLOCKS)]
    reads += [
        tuple(phase_row(b, p)[cut_col] for p in range(4))
        for b in range(_BLOCKS, 2 * _BLOCKS)
    ]
    for shift in (192, 288, 576):
        mismatches = sum(
            reads[b][p] != reads[b + shift][p] for b in range(_BLOCKS) for p in range(4)
        )
        if bool(mismatches) != (shift != 576):
            raise AssertionError(
                f"unexpected mismatch count at shift {shift}: {mismatches}"
            )
        print(f"shift={shift} mismatches={mismatches}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default=None, help="C compiler path")
    args = parser.parse_args()
    run_check(cc=args.cc)


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
