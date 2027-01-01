"""Exhaustive checks for cut padding and the rational sign comparison."""
from fractions import Fraction
from itertools import combinations
from math import ceil


def crossing(edges, mask):
    return sum(((mask >> i) ^ (mask >> j)) & 1 for i, j in edges)


def check_reduction(u, p, q, epsilon):
    """Enumerate the input graphs and all cuts of their disjoint sums."""
    t = (u + 1) ** ceil(1 / epsilon)
    N, d = q * t - u, p * t
    n = u + 2 * N
    assert u < d < N
    excess = d - Fraction(p * n, 2 * q)
    assert 0 <= excess and excess ** epsilon.denominator <= n ** epsilon.numerator
    links = {(u + i, u + N + (i + j) % N) for i in range(N) for j in range(d)}

    def cost(edges, order, mask):
        k = mask.bit_count()
        return p * k * (order - k) - q * crossing(edges, mask)

    pairs = list(combinations(range(u), 2))
    for bits in range(1 << len(pairs)):
        base = {edge for i, edge in enumerate(pairs) if bits >> i & 1}
        padded = base | links
        assert max(crossing(padded, 1 << i) for i in range(n)) == d
        assert all(cost(padded, n, 1 << i) > 0 for i in range(n))
        assert min(cost(base, u, x) for x in range(1 << u)) == min(
            cost(padded, n, y) for y in range(1 << n))


def check_padding(u, N, p, q):
    # Scale every cost by q. Check the padding cost for every mixed shore.
    assert p * (u + N) % q == 0
    d = p * (u + N) // q
    assert 0 < d <= N
    links = {(i, N + (i + j) % N) for i in range(N) for j in range(d)}
    assert len(links) == d * N
    for i in range(2 * N):
        assert crossing(links, 1 << i) == d

    def increment(v, y):
        k = y.bit_count()
        return (p * ((v + k) * (u + 2 * N - v - k) - v * (u - v))
                - q * crossing(links, y))

    extra = []
    for v in range(u + 1):
        assert increment(v, (1 << N) - 1) == 0
        costs = []
        for y in range(1 << (2 * N)):
            k = y.bit_count()
            diff = increment(v, y)
            if k <= N:
                assert diff >= p * (N - k) * (k + 2 * v)
            costs.append(diff)
        extra.append(min(costs))

    pairs = list(combinations(range(u), 2))
    for mask in range(1 << len(pairs)):
        base = [edge for i, edge in enumerate(pairs) if mask >> i & 1]
        costs = [p * x.bit_count() * (u - x.bit_count()) - q * crossing(base, x)
                 for x in range(1 << u)]
        assert min(costs) == min(z + extra[x.bit_count()] for x, z in enumerate(costs))


def check_mediants():
    def sign(x):
        return (x > 0) - (x < 0)

    for n in range(2, 14):
        breaks = sorted({Fraction(i, j) for j in range(1, n + 1) for i in range(j + 1)})
        for left, right in zip(breaks, breaks[1:]):
            r = Fraction(left.numerator + right.numerator,
                         left.denominator + right.denominator)
            assert left < r < right and r.denominator <= 2 * n
            for a in range(n):
                for b in range(1, n):
                    assert sign(a - r * b) == sign(a - (left + right) * b / 2)
                    assert (a - left * b) * (a - right * b) >= 0


if __name__ == "__main__":
    for case in [(0, 2, 3, Fraction(1, 3)), (1, 1, 2, Fraction(2, 3)),
                 (2, 2, 3, Fraction(1)), (3, 1, 2, Fraction(1))]:
        check_reduction(*case)
    for case in [(3, 3, 1, 2), (4, 4, 1, 2), (3, 6, 1, 3),
                 (3, 6, 2, 3), (5, 5, 2, 5)]:
        check_padding(*case)
    check_mediants()
    print("Cut minima, mixed shores and mediant signs agree.")
