"""Check the installed decimal-edge kernel against independent integer arithmetic."""

from random import Random

from number_compiler.kernels import DecimalEdgeKernel, decimal_edge_kernel


def _advance(value: int, multiplier: int, ticks: int) -> int:
    for _ in range(ticks):
        reversed_value = int(str(value)[::-1])
        value = (
            value + reversed_value if multiplier == 1 else multiplier * reversed_value
        )
    return value


def _digits(value: str) -> bytes:
    return bytes(map(int, value))


def _matches(
    result: tuple[bytes | None, bytes | None, int, int], expected: int
) -> tuple[bytes, bytes, int]:
    high, low, width, cells = result
    assert high is not None and low is not None and cells > 0
    word = str(expected)
    assert width == len(word)
    assert high == _digits(word[: len(high)])
    assert low == _digits(word[::-1][: len(low)])
    return high, low, width


def _check_resume(run: DecimalEdgeKernel) -> None:
    random = Random(425)
    for multiplier in (1, 2, 5):
        for _ in range(40):
            seed = random.randrange(10**639, 10**640)
            if multiplier != 1:
                seed = seed // 10**12 * 10**12
            word = str(seed)
            source = (_digits(word[:128]), _digits(word[::-1][:128]), len(word))
            first = run(*source, 8, multiplier, 700)
            progress = _matches(first, _advance(seed, multiplier, 8))
            later = run(*progress, 4, multiplier, 700)
            _matches(later, _advance(seed, multiplier, 12))
            restart = run(*source, 12, multiplier, 700)
            assert restart[:3] == later[:3]
            assert restart[3] == first[3] + later[3]
            assert run(*progress, 0, multiplier, 700) == (*progress, 0)


def _check_refusal(run: DecimalEdgeKernel) -> None:
    # The inward reset lies outside these EQ-only edges.
    assert run(bytes([3]) * 12, bytes([6]) * 12, 60, 1, 1, 64) == (None, None, 0, 0)
    # A birth exceeds the state limit after both carry lanes were evaluated.
    refused = run(bytes([9]) * 12, bytes([9]) * 12, 60, 1, 1, 60)
    assert refused == (None, None, 0, 22)
    # The first step succeeds. The second cannot preserve a nonempty aperture.
    assert run(bytes([9, 9, 9]), bytes([0, 8, 8]), 60, 2, 2, 64) == (
        None,
        None,
        0,
        2,
    )


def main() -> None:
    run = decimal_edge_kernel()
    assert run is not None
    _check_resume(run)
    _check_refusal(run)


if __name__ == "__main__":
    main()
